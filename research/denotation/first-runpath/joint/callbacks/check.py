"""Compare real finalization effects for first RUNPATH on two linked executables."""
import json
from pathlib import Path
import runpy
import struct
import sys
import tempfile

HERE = Path(__file__).resolve().parent
FAMILY = HERE.parents[1]
prior = runpy.run_path(str(FAMILY / "construction/replay.py"))
callbacks = runpy.run_path(str(FAMILY / "finalizers/linked.py"))["source"]
run = prior["run"]


def build(work, priority):
    source = callbacks.replace("destructor(202)", f"destructor({priority})")
    source += """
#include <link.h>
int exported_api(void) { return 42; }
int main(int argc, char **argv) {
    if (argc > 1) {
        char view[] = "0/0 ";
        for (const ElfW(Dyn) *d = _DYNAMIC; d->d_tag != DT_NULL; d++) {
            if (d->d_tag == DT_FINI) view[0] = '1';
            if (d->d_tag == DT_FINI_ARRAYSZ)
                view[2] = '0' + d->d_un.d_val / sizeof(void *);
        }
        write(1, view, 4);
    }
    run();
    return 0;
}
"""
    (work / "guest.c").write_text(source)
    (work / "guest.map").write_text("MYAPP_1.0 { global: exported_api; local: *; };\n")
    run("cc", "-Werror", "-O0", "-no-pie", "-fno-pie", "-fuse-ld=lld", "-rdynamic",
        "-Wl,--version-script=guest.map", "-Wl,-fini,legacy", "-o", "guest", "guest.c", cwd=work)
    return work / "guest"


def finalizers(exe, fixed):
    tags, _, _, _, _, read = prior["h"]["image"](exe.read_bytes())
    addr, size = tags[26], tags[28]
    words = lambda where, length: [n for n, in struct.iter_unpack("<Q", read(where, length))]
    return {"legacy": tags.get(13), "array": words(addr, size), "address": addr,
            "bytes": size, "at_original": words(*(fixed or (addr, size)))}


def upstream(work, tool):
    observations = {}
    for priority, trace in [(202, b"BHML"), (404, b"BMHL")]:
        src, out = build(work, priority), work / "upstream-output"
        result = run(tool, "--print-rpath", "--set-rpath", prior["path"], "--output", out, src)
        assert result.stdout == b"\n" and run(tool, "--print-rpath", out).stdout == (prior["path"]+"\n").encode()
        out.chmod(0o755)
        assert run(out).stdout == trace
        observations[trace.decode()] = {"source": prior["digest"](src), "output": prior["digest"](out),
                                      "view": run(out, "--view").stdout.decode()}
    return {"native": prior["digest"](tool), "traces": observations}


def check(work, tool):
    results = {}
    for priority, trace in [(202, b"BHML"), (404, b"BMHL")]:
        src = build(work, priority)
        before = finalizers(src, None)
        fixed = before["address"], before["bytes"]
        assert before["legacy"] and before["bytes"] == 24 and run(src).stdout == trace
        assert run(src, "--view").stdout == b"1/3 " + trace
        bare, printed = work / "bare", work / "printed"
        selected = prior["ROOT"] / "editor/.lake/build/bin/patchelf"
        bare.write_bytes(b"destination")
        refusal = run(selected, "--set-rpath", prior["path"], "--output", bare, src, check=False)
        assert refusal.returncode == 1 and b"no suitable startup DYNAMIC mapping" in refusal.stderr
        assert bare.read_bytes() == b"destination"
        for flags, dest in [([], bare), (["--print-rpath"], printed)]:
            write = run(tool, *flags, "--set-rpath", prior["path"], "--output", dest, src, check=False)
            assert write.returncode == 0, write.stderr.decode()
            assert write.stdout == (b"\n" if flags else b"")
            assert run(tool, "--print-rpath", dest).stdout == (prior["path"]+"\n").encode()
            dest.chmod(0o755)
            assert run(dest).stdout == trace
            assert run(dest, "--view").stdout == b"0/4 " + trace
        assert bare.read_bytes() == printed.read_bytes()
        after = finalizers(bare, fixed)
        assert after["legacy"] is None
        assert after["array"] == [before["legacy"], *before["array"]]
        assert before.pop("at_original") == after.pop("at_original") == before["array"]
        results[trace.decode()] = {"source": prior["digest"](src), "emitted": prior["digest"](bare),
                                   "before": before, "after": after}
    left, right = (r["before"] for r in results.values())
    assert left["legacy"] == right["legacy"] and sorted(left["array"]) == sorted(right["array"])
    return {"candidate": prior["digest"](tool), "selected": prior["digest"](selected),
            "requested": prior["path"], "traces": results}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="patchelf-callback-trace-") as directory:
        work = Path(directory)
        if sys.argv[1:] == ["--upstream"]:
            moved = runpy.run_path(str(prior["PRIOR"] / "package/moved.py"))
            moved["build"](work)
            result = upstream(work, work / "upstream")
        else:
            result = check(work, Path(sys.argv[1]).resolve(strict=True))
        print(json.dumps(result, indent=2))
