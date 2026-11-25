"""Cold-check the scan laws and measure their premises on both linked originals."""
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
PIN = "4533b4dbccd45caad9a0160486193bf38e8fc1ff"
FIXTURE = ROOT / "research/compact-editor/active-table-source/lld-first/readers/replay.py"


def profiling_cell(exe, root, rows, hook, libs, env, expected_output):
    address = root + 16*len(rows)
    fmt = " ".join("%lu" for _ in rows)
    words = ", ".join(f"*(unsigned long*){root+16*i}" for i in range(len(rows)))
    commands = ["set debuginfod enabled off", "set disable-randomization off",
                f"set environment LD_LIBRARY_PATH {libs}"]
    if hook:
        commands.append(f"set environment LD_PRELOAD {hook}")
    commands += ["start", f'printf "compiled-tags {fmt}\\n", {words}',
                 f'printf "tag-at-boundary %lu\\n", *(unsigned long*){address}',
                 f"info symbol *(unsigned long*){address}",
                 f'printf "tag-after-boundary %lu\\n", *(unsigned long*){address + 16}', "continue"]
    args = [opt for command in commands for opt in ("-ex", command)]
    output = subprocess.check_output(["gdb", "-nx", "-batch", *args, "--args", exe], text=True, env=env)
    assert expected_output + "[Inferior " in output and "exited normally]" in output
    compiled = re.search(r"^compiled-tags ([0-9 ]+)$", output, re.M)[1]
    assert list(map(int, compiled.split())) == [t for t, _ in rows]
    tag = int(re.search(r"^tag-at-boundary (\d+)$", output, re.M)[1])
    assert re.search(r"^tag-after-boundary 0$", output, re.M)
    if hook:
        assert f"__gmon_start__ in section .text of {hook}" in output and tag > 2**32-1
    else:
        assert tag == 0
    return tag


def joint_theorem(name, rows):
    tags = [t for t, _ in rows]
    assert tags.count(13) == 1 and 29 not in tags and 0x6ffffffb not in tags
    return f"""
private def {name} : List Nat := {tags}

theorem {name}_joint {{f : Format}} {{b : ByteArray}} {{n gmon : Nat}} {{rows : List WordRow}}
    (size : b.size = n*(2*f.width)) (read : wordsIn f b = .ok rows)
    (got : ∀ r, cellAt f b {len(tags)} = .ok r → r.1 = gmon) (high : 2^32-1 < gmon)
    (admit : ∀ r ∈ rows, r.1 ∈ 29 :: flags1 :: {name})
    (keep : List.Subperm (29 :: flags1 :: {name}.erase 13) (rows.map Prod.fst)) : False := by
  have low : (29 :: flags1 :: {name}).all (· ≤ 2^32-1) = true := by decide
  have outside : gmon ∉ 29 :: flags1 :: {name} :=
    fun h => (Nat.not_le_of_gt high) (of_decide_eq_true (List.all_eq_true.mp low gmon h))
  have bound := Anchored.capacity size read (fun r h => by rw [got r h]; exact outside) admit keep
  exact (Nat.not_le_of_gt (by decide : {len(tags)} < (29 :: flags1 :: {name}.erase 13).length)) bound

#print axioms {name}_joint
"""


def check(work):
    h = runpy.run_path(str(FIXTURE))
    env = {"PATH": str(h["SDK"]) + ":" + os.defpath, "LEAN_PATH": str(work), "LC_ALL": "C"}
    batteries = Path(os.environ.get("PATCHELF_BATTERIES", ROOT.parent / "mathlib4/.lake/packages/batteries"))
    rev = subprocess.check_output(["git", "-C", batteries, "rev-parse", "HEAD"], text=True).strip()
    assert rev == "4af7237d146261353907b06a01b6f3fc06cfa067"
    env["LEAN_PATH"] += os.pathsep + str(batteries / ".lake/build/lib/lean")
    sources = {}

    def compile_module(module):
        dest = Path(*module.split(".")).with_suffix(".lean")
        if module in sources:
            return
        data = ((HERE / dest).read_bytes() if module == "Anchored" else
                subprocess.check_output(["git", "-C", ROOT, "show", f"{PIN}:editor/{dest}"]))
        for dep in re.findall(rb"^import (Editor\.[\w.]+)", data, re.M):
            compile_module(dep.decode())
        (work/dest).parent.mkdir(exist_ok=True, parents=True)
        (work/dest).write_bytes(data)
        flags = ["-DwarningAsError=true"] if module == "Anchored" else []
        subprocess.run(["lean", *flags, "-o", dest.with_suffix(".olean"), dest], cwd=work, env=env, check=True)
        sources[module] = len(data.splitlines())

    compile_module("Anchored")
    subprocess.run(["leanchecker", "--fresh", "Anchored"], cwd=work, env=env, check=True)
    h["sources"](work)
    package = FIXTURE.parents[1] / "package"
    sys.path.insert(0, str(package))
    import moved
    import installed_zlib
    w = work / "zlib"
    w.mkdir()
    moved.build(w)
    installed_zlib.installed(w, {"lean":moved.LEAN, "upstream":w/"upstream"}, moved.OLD,
                             moved.REQUESTED, moved.live, moved.write)
    zlib = json.loads((HERE.parents[1]/"package/results.json").read_text())
    expected = [(work/"vexe-lld", "a066a8b40f18081ac36273a673ec4ea623b3543f66ede30bc782af98215e71ed"),
                (w/"zlib-first", zlib["subjects"]["selected"]["first"]["source"])]
    hook = work / "profiling.so"
    subprocess.run(["cc", "-Wall", "-Werror", "-shared", "-fPIC", "-xc", "-", "-o", hook],
                   input="void __gmon_start__(void) {}\n", text=True, env=h["FIXED"], check=True)
    facts = ["import Anchored", "open Editor Header Dynamic"]
    for label, (path, sha) in zip(("official", "privateZlib"), expected, strict=True):
        b = path.read_bytes()
        assert hashlib.sha256(b).hexdigest() == sha
        tags, _, debug, _, _, read = h["image"](b)
        _, _, segments, _ = h["directory"](b)
        owner, = [p for _,p in segments if p[0] == 2]
        root, size = owner[3], owner[5]
        symbols = subprocess.check_output(["readelf", "-sW", path]).splitlines()
        compiled, = [int(line.split()[1],16) for line in symbols if line.split()[-1:] == [b"_DYNAMIC"]]
        assert compiled == root
        rows = list(h["DYN"].iter_unpack(read(root,size)))
        prior = h["DYN"].unpack(read(root-16,16))
        ordinal, = [i for i,(t,_) in enumerate(rows) if t == 21]
        assert rows[-1][0] == 0 and all(t not in (0,29) for t,_ in rows[:-1])
        assert debug == root+16*ordinal+8 and root-16 == tags[26] and root-8 == tags[25]
        assert prior[0] not in {0,29,*tags}
        boundary = root + size
        relocs = subprocess.check_output(["readelf", "-rW", path], text=True, env=h["FIXED"])
        assert re.search(fr"^{boundary:016x}\s+.* R_AARCH64_GLOB_DAT\s+\S+ __gmon_start__ \+", relocs, re.M)
        assert re.search(fr"^{boundary+16:016x}\s+.* R_AARCH64_GLOB_DAT\s+\S+ _ITM_registerTMCloneTable \+", relocs, re.M)
        assert read(boundary, 16)[:8] == bytes(8)
        for supplied in (None, hook):
            profiling_cell(path, compiled, rows, supplied, w/"installed/lib", h["FIXED"],
                           "42" if label == "official" else "42 1.3.2 relocated package\n")
        facts.append(joint_theorem(label, rows))
        print(json.dumps({"source": sha, "joint_required_with_stop": len(rows)+1,
                          "profiling_tag_above_uint32": True, "successor_tag_at_main": 0,
                          "declared_cells": len(rows), "root": root, "debug_ordinal": ordinal,
                          "preceding_pair": prior, "full_compiled_target_stop": boundary}))
    (work/"Captured.lean").write_text("\n".join(facts))
    subprocess.run(["lean", "-DwarningAsError=true", "-o", "Captured.olean", "Captured.lean"], cwd=work, env=env, check=True)
    subprocess.run(["leanchecker", "--fresh", "Captured"], cwd=work, env=env, check=True)
    print(json.dumps({"imported_lean":sum(sources.values())-sources["Anchored"], "proof_lean":sources["Anchored"]}))


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="patchelf-anchored-source-") as tmp:
        check(Path(tmp))
