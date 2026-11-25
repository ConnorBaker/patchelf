"""Try two original rows before the link-time DYNAMIC root on the same inputs."""
import json
import os
from pathlib import Path
import re
import runpy
import struct
import tempfile

HERE = Path(__file__).resolve().parent
FIXTURES = HERE.parents[1] / "compact-editor/active-table-source/lld-first"
prior = runpy.run_path(str(FIXTURES / "root-suffix/spare/replay.py"))
h, run, editor, target, sdk = (prior[k] for k in ("h", "run", "editor", "request", "sdk"))
DYN = h["DYN"]
NEEDED, STRTAB, STRSZ, RUNPATH, VERDEFNUM = 1, 5, 10, 29, 0x6ffffffd


def tables(raw, original):
    _, _, ph, _ = h["directory"](raw)
    dyn, = [row for _, row in ph if row[0] == 2]
    rows = list(DYN.iter_unpack(raw[dyn[2]:dyn[2]+dyn[5]]))
    assert rows[-1] == (0, 0) and all(k for k, _ in rows[:-1])
    active = dict(rows[:-1])
    pool = h["image"](raw)[1]
    assert len(pool) == active[STRSZ]
    def cstring(idx):
        return pool[idx:pool.index(0, idx)].decode()
    def names(xs):
        tags = dict(xs)
        assert tags[STRTAB] == active[STRTAB]
        path = cstring(tags[RUNPATH]) if RUNPATH in tags else ""
        needs = [cstring(i) for tag, i in xs if tag == NEEDED]
        bounded = (STRSZ in tags and (not path or tags[RUNPATH]+len(path) < tags[STRSZ]))
        return {"requested": path == target, "bounded": bounded, "needed": needs}
    skip, rem = divmod(original-dyn[3], DYN.size)
    assert skip in (0, 1) and not rem
    return names(rows[:-1]), names(rows[skip:-1]), dyn, rows


def package(w, source, linked):
    raw = source.read_bytes()
    src = h["image"](raw)
    orig_root, = [p[3] for _, p in h["directory"](raw)[2] if p[0] == 2]
    base, _, _, original_rows = tables(raw, orig_root)
    assert len(original_rows) == len({key for key, _ in original_rows}) == 26
    init, = struct.unpack("<Q", src[-1](src[0][25], 8))
    fini, = struct.unpack("<Q", src[-1](src[0][26], 8))
    runtime = h["FIXED"] | {"LD_PRELOAD": f"{w}/live.so:{w}/arrays.so:{w}/bounded.so",
                            "ORIGINAL_DYNAMIC_ROOT": str(orig_root), "ORIGINAL_DEBUG_SLOT": str(src[2]),
                            "ORIGINAL_INIT_SLOT": str(src[0][25]), "ORIGINAL_FINI_SLOT": str(src[0][26])}
    def observe(exe, expected, expect_code, bounded):
        guest = run(exe, *([expected] if linked else []), env=runtime, check=False)
        assert guest.returncode == expect_code
        assert f"bounded path [{bounded}]".encode() in guest.stderr
        if linked:
            assert f"linked={expected if not expect_code else ''} active={expected} value=42" in guest.stdout.decode()
        else:
            assert guest.stdout == b"42"
        observed = {k:int(v) for k,v in re.findall(r"([a-z_]+)=(\d+)",guest.stderr.decode())}
        assert observed["value"] == 42 and observed["fixed_init"] >= 0
        assert observed["active_init"] == init and observed["active_fini"] == fini
        assert observed["live"] == observed["same_debug"] == 1 and observed["debug"] == src[2]
        assert observed["writable"] == observed["old_writable"] == 0
        return observed["fixed_init"], observed["fixed_fini"]
    assert observe(source, "", 0, "<absent>") == (init, fini)
    out, reserve, placed = (w/n for n in ("out","reserved","placed"))
    out.write_bytes(b"sentinel")
    refused = run(editor, "--set-rpath", target, "--output", out, source, check=False)
    assert refused.returncode == 1 and out.read_bytes() == b"sentinel"
    reserve.write_bytes(h["reserve"](raw, True))
    cases = {}
    for label, prefix_tag in (("ordinary-pool", VERDEFNUM), ("initializer-locked-pool", STRSZ)):
        prep = reserve
        if prefix_tag == STRSZ:
            index = init-len(target)-1
            env = {"PATH": str(sdk)+":"+os.environ["PATH"], "HOME": os.environ["HOME"]}
            run(sdk/"lake", "env", "lean", "-DwarningAsError=true", "--run", FIXTURES/"readers/Pool.lean",
                reserve, str(index), target, placed, cwd=h["REPO"]/"editor/proofs", env=env)
            prep = placed
        run(editor, "--set-rpath", target, "--output", out, prep)
        before = out.read_bytes()
        printed = run(editor, "--print-rpath", "--set-rpath", target, "--output", out, prep)
        assert printed.stdout == b"\n"
        assert before == out.read_bytes()
        out.chmod(0o755)
        active, compiled, dyn, rows = tables(before, orig_root)
        assert active["requested"] and not compiled["requested"]
        observe(out, target, int(linked), "<absent>")
        assert rows[0][0] == RUNPATH
        assert {key for key, _ in rows} == {RUNPATH} | {key for key, _ in original_rows}
        idx, = [i for i,(tag, _) in enumerate(rows) if tag == prefix_tag]
        data = bytearray(before)
        DYN.pack_into(data, dyn[2], *rows[idx])
        DYN.pack_into(data, dyn[2]+idx*DYN.size, *rows[0])
        out.write_bytes(data)
        active, compiled, _, _ = tables(data, orig_root)
        assert active["requested"] and compiled["requested"]
        assert active["needed"] == compiled["needed"] == base["needed"]
        assert active["bounded"] and compiled["bounded"] == (prefix_tag == VERDEFNUM)
        assert run(editor, "--print-rpath", out).stdout == target.encode()+b"\n"
        fixed_init, fixed_fini = observe(out, target, 0, target if compiled["bounded"] else "<missing bound>")
        assert (fixed_init == init) == (prefix_tag == STRSZ) and fixed_fini == prefix_tag != fini
        assert h["versions"](out) == h["versions"](source)
        cases[label] = {"bytes": len(data), "sha256": h["sha"](data), "compiled": compiled,
                        "fixed_initializer": fixed_init, "fixed_finalizer": fixed_fini,
                        "bytes_changed_from_prefixed_result": sum(a != b for a,b in zip(before,data,strict=True))}
    return {"original": h["sha"](raw), "init": init, "fini": fini, "original_root": orig_root, "cases": cases}


if __name__ == "__main__":
    assert h["sha"](editor.read_bytes()) == prior["native"]
    with tempfile.TemporaryDirectory(prefix="patchelf-suffix-rows-") as temp:
        w = Path(temp)
        h["sources"](w)
        run("cc", "-Wall", "-Wextra", "-Werror", "-shared", "-fPIC", HERE/"bounded.c", "-o", w/"bounded.so")
        official = w/"vexe-lld"
        linked, _ = prior["parent"]["guest"](w, "lld", "")
        assert h["sha"](official.read_bytes()) == "a066a8b40f18081ac36273a673ec4ea623b3543f66ede30bc782af98215e71ed"
        assert h["sha"](linked.read_bytes()) == json.loads((FIXTURES/"linked-reader.json").read_text())["cases"]["first"]["sha256"]
        print(json.dumps({"selected": prior["native"], "official": package(w, official, False),
                          "compiled": package(w, linked, True)}, indent=2))
