"""Check the storage theorem's premises on the original and the exact candidate write list."""
import hashlib
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
JOINT = HERE.parent
CALLBACKS = runpy.run_path(str(JOINT / "callbacks/check.py"))
PRIOR = CALLBACKS["prior"]
ROOT = PRIOR["ROOT"]


def instrument(work, text):
    # Expose the candidate's original construction immediately before emit.
    # The ordinary native independently runs its later publication checks.
    marker = "  let out := emit (src ++ ⟨Array.replicate (next-src.size) 0⟩ ++ src.extract page l.file.stop) ws\n"
    assert text.count(marker) == 1
    schema = "ByteArray × List Nat"
    text = text[:text.index(marker)].replace(": Except String ByteArray := do", f": Except String ({schema}) := do")
    text += """
  let p := delta + l.file.pos
  let w := put (p-8) 0 fini
  let i := ws.idxOf w
  let before := ws.take i
  let after := ws.drop (i+1)
  let len := arr.file.len
  let base := src ++ ⟨Array.replicate (next-src.size) 0⟩ ++ src.extract page l.file.stop
  let apart := fun (lo : Nat) (x : Nat × ByteArray) => x.1+x.2.size ≤ lo || p+len ≤ x.1
  unless f.wide && !f.big && src.size ≤ next && l.file.stop ≤ src.size &&
    page+8 ≤ arr.file.pos && arr.file.pos+len ≤ l.file.stop && 8 ≤ arr.va &&
    arr.file.pos == l.file.pos && fini < 256^8 &&
    ws == before ++ w :: after && before.all (apart p) && after.all (apart (p-8))
    do throw "outside storage theorem domain"
  let out := emit base ws
  let wrong := put (p-8) 0 (fini+1)
  let run := fun xs => emit base (before ++ xs ++ after)
  unless run [wrong,w] == out && run [w,wrong] != out &&
    (← f.read (run [w,wrong]) (p-8) 8) == fini+1 do throw "ordered override control"
  return (out,[src.size,page,l.file.stop,next,arr.file.pos,len,arr.va,fini,p,i,after.length])
end FirstRunpath

def main (args : List String) : IO Unit := do
  let [src,path,out] := args | throw (IO.userError "original path published")
  let (built, geometry) ← IO.ofExcept (FirstRunpath.realize (← IO.FS.readBinFile src) path.toUTF8)
  unless built == (← IO.FS.readBinFile out) do throw (IO.userError "ordinary file differs")
  IO.println (String.intercalate " " (geometry.map toString))
"""
    driver = work / "Inspect.lean"
    driver.write_text(text)
    return driver


def replay(work, native):
    digest = PRIOR["digest"](native)
    old = "a8495af24de138da30a0cbfd564de784b79720f118934deee919a78ae4b76ceb"
    aligned = "321bfcbc49efb6731ba7a4b080e02c4bee8984581732316c6d9c98acfb498eaa"
    commit = "6c769c6aae85af11fa7c8f8c44c5a4ed00831344"
    if digest == old:
        text = subprocess.check_output(["git", "show", f"{commit}:{(JOINT / 'FirstRunpath.lean').relative_to(ROOT)}"],
                                   cwd=ROOT)
        expected = "09ced741e0d108255387740b344b5a74a93159c3241a9fafb213d7a30cec0812"
    elif digest == aligned:
        text = (JOINT / "FirstRunpath.lean").read_bytes()
        expected = "958969dbebf1fcd5821d190145b1abae2437980c895afddccf003a321b5caaa0"
    else:
        raise ValueError("unknown candidate digest")
    assert hashlib.sha256(text).hexdigest() == expected
    sdk = str(PRIOR["h"]["SDK"])
    env = os.environ | {"PATH": sdk + ":" + os.environ["PATH"],
                        "LEAN_PATH": str(ROOT / "editor/.lake/build/lib/lean")}
    driver = instrument(work, text.decode())
    result = {}
    for name in ["versioned", "priority202", "priority404"]:
        case = work / name
        case.mkdir()
        if name == "versioned":
            PRIOR["h"]["sources"](case)
            src = case / "vexe-lld"
        else:
            src = CALLBACKS["build"](case, int(name.removeprefix("priority")))
        out = case / "new"
        PRIOR["run"](native, "--set-rpath", PRIOR["path"], "--output", out, src)
        execution = subprocess.run(["lean", "-DwarningAsError=true", "--run", driver,
                                          src, PRIOR["path"], out], env=env, text=True, capture_output=True)
        if execution.returncode:
            raise RuntimeError(execution.stdout + execution.stderr)
        fields = execution.stdout.split()
        keys = "source_bytes page_start load_end next_page array_offset array_bytes array_va fini copied_array_offset earlier later".split()
        geom = dict(zip(keys, map(int, fields), strict=True))
        old = CALLBACKS["finalizers"](src, None)
        new = CALLBACKS["finalizers"](out, (old["address"], old["bytes"]))
        assert (old["address"], old["bytes"], old["legacy"]) == (geom["array_va"], geom["array_bytes"], geom["fini"])
        assert new["array"] == [old["legacy"], *old["array"]] and new["at_original"] == old["array"]
        assert new["address"]+8 == old["address"] and new["legacy"] is None
        result[name] = {"original": PRIOR["digest"](src), "published": PRIOR["digest"](out),
                        "source_and_schedule": geom, "original_words": old["array"], "new_words": new["array"]}
    return {"native": PRIOR["digest"](native), "source": hashlib.sha256(text).hexdigest(), "cases": result}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="patchelf-storage-replay-") as temporary:
        print(json.dumps(replay(Path(temporary), Path(sys.argv[1]).resolve()), indent=2))
