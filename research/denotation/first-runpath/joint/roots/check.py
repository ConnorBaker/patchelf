"""Read both RUNPATH roots, the original root's bound, and the debugger in a live process."""
import json
from pathlib import Path
import re
import runpy
import tempfile

here = Path(__file__).resolve().parent
package = runpy.run_path(str(here.parent / "package/check.py"))
src = package["source"]
h, run, target = src["h"], src["run"], src["path"]
pin = json.loads((here.parent / "package/aligned.json").read_text())


def observe(file, linked, wanted, env, root, debug):
    guest = run(file, *([wanted] if linked else []), env=env)
    bounded, = re.findall(r"bounded path \[(.*?)\]", guest.stderr.decode())
    assert bounded == (wanted or "<absent>")
    live = dict((k, int(v)) for k, v in re.findall(r"([a-z_]+)=(\d+)", guest.stderr.decode()))
    assert live["debug"] == debug and live["live"] == live["old_live"] == live["same_debug"] == 1
    assert live["page"] == 4096 and live["writable"] == live["old_writable"] == 0 and live["value"] == 42
    result = {"bounded": bounded, "debug": debug, "same_live_pointer": True, "versioned_value": 42}
    if linked:
        pattern = r"linked_table=(0x[\da-f]+) active_table=(0x[\da-f]+) linked=(\S*) active=(\S*) value=42\n"
        compiled, active, path1, path2 = re.fullmatch(pattern, guest.stdout.decode()).groups()
        assert int(compiled, 16) == int(active, 16) == root and path1 == path2 == wanted
        result.update(compiled=compiled, active=active, both_paths=wanted)
    else:
        assert guest.stdout == b"42"
    return result


def check(tmp, native):
    h["sources"](tmp)
    run("cc", "-Wall", "-Wextra", "-Werror", "-shared", "-fPIC", here.parents[1] / "bounded.c",
        "-o", tmp / "bounded.so")
    prior = src["PRIOR"]
    run("cc", "-O0", "-no-pie", "-fno-pie", "-fuse-ld=lld", "-rdynamic", "-Wl,--version-script=vexe.map",
        "-o", "reader", prior / "linked-reader.c", cwd=tmp)
    expected = json.loads((prior / "linked-reader.json").read_text())["cases"]["first"]["sha256"]
    official = json.loads((here.parent / "receipt.json").read_text())
    results = {}
    for name, linked in (("vexe-lld", False), ("reader", True)):
        file, out = tmp / name, tmp / "out"
        raw = file.read_bytes()
        assert src["digest"](file) == (expected if linked else official["original"])
        root, = [p[3] for _, p in h["directory"](raw)[2] if p[0] == 2]
        symbols = run("readelf", "-sW", file).stdout.decode()
        (compiled,) = re.findall(r"^\s*\d+: ([a-fA-F0-9]+)\s+\d+\s+\S+\s+\S+\s+\S+\s+\S+\s+_DYNAMIC$", symbols, re.M)
        assert int(compiled, 16) == root
        tags, _, debug, *_ = h["image"](raw)
        env = h["FIXED"] | {"LD_PRELOAD": f"{tmp}/bounded.so:{tmp}/live.so",
                            "ORIGINAL_DYNAMIC_ROOT": str(root), "ORIGINAL_DEBUG_SLOT": str(debug),
                            "ORIGINAL_INIT_SLOT": str(tags[25])}
        before = observe(file, linked, "", env, root, debug)
        result = run(native, "--set-rpath", target, "--output", out, file)
        assert not result.stdout and not result.stderr
        if not linked:
            assert src["digest"](out) == official["emitted"]
        out.chmod(0o755)
        after = observe(out, linked, target, env, root, debug)
        results[name] = {"original": src["digest"](file), "emitted": src["digest"](out),
                         "root": root, "before": before, "after": after}
    return {"native": src["digest"](native), "cases": results}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="patchelf-joint-roots-") as directory:
        work = Path(directory)
        native = package["build_pinned"](work, pin["source"])
        assert src["digest"](native) == pin["native"]
        print(json.dumps(check(work, native), indent=2))
