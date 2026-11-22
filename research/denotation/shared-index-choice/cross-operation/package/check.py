"""Rebuild the selected source dependencies and check the typed composition laws."""
import argparse
import os
import struct
from pathlib import Path
import subprocess
import tempfile

from replay import FIRST, NEXT, OLD, NEW, fixture, observe

SOURCE = "92d3438f49baacc790ba956b413263961a70aa20"
MODULES = ["Patchelf.Elf.Layout", "Patchelf.Elf.Basic", "Patchelf.Elf.StringSection",
           "Patchelf.Elf.DynamicSection", "Patchelf.Elf.Reader", "Patchelf.Elf.Writer", "Composition"]


def check_original(sdk, stage, env):
    fixture(stage / "pkg")
    app = stage / "pkg/bin/app"
    for section in ["dynstr", "dynamic"]:
        subprocess.run(["objcopy", "-O", "binary", "-j", "." + section, app, stage / section], check=True)
    pool = (stage / "dynstr").read_bytes()
    table = (stage / "dynamic").read_bytes()
    image = app.read_bytes()
    assert image.count(table) == 1 and image.count(pool) == 1
    table_at, pool_at = image.index(table), image.index(pool)
    rows = list(struct.iter_unpack("<QQ", table))
    rows = rows[:next(i for i, (tag, _) in enumerate(rows) if tag == 0)]
    fields = [table_at + 16 * j + 8 for j, (tag, _) in enumerate(rows) if tag == 1]
    path_field, = [table_at + 16 * j + 8 for j, (tag, _) in enumerate(rows) if tag == 29]
    original_paths = [idx for tag, idx in rows if tag == 29]
    assert len(original_paths) == 1
    orig = [i for tag, i in rows if tag == 1]
    texts = [OLD, NEW, FIRST + ":" + NEXT]
    old, new, path = [pool.index(text.encode() + bytes([0])) for text in texts]
    assert old in orig and pool[new-1] != 0 and pool[path-1] != 0
    wanted = ",".join(str(new if i == old else i) for i in orig)
    # Use the executable decoder and its runtime bounds proofs. Reducing the
    # hundreds of literal pool bytes during elaboration needlessly exhausted recursion.
    (stage / "Fixture.lean").write_text(f'''import Composition
import Patchelf.Elf.Reader
import Patchelf.Elf.Writer
open Patchelf.Elf
def main : IO Unit := do
  let image ← IO.FS.readBinFile "pkg/bin/app"
  let bytes := image.extract {pool_at} {pool_at + len(pool)}
  let value := fun (b : ByteArray) i => (Reader.readU64 b i).toNat
  let fields : Array Nat := #{fields}
  if h : (StringTable.mk bytes).WellFormed then
    let p : StringSection := ⟨bytes,h⟩
    let offset := fun i => (List.finRange p.size).find? (fun x => x.val == i)
    let some needed := (fields.map (value image)).mapM offset | throw (IO.userError "dependency index")
    let some original := offset (value image {path_field}) | throw (IO.userError "old path index")
    let some path := offset {path} | throw (IO.userError "path witness")
    let some name := offset {new} | throw (IO.userError "name witness")
    let source : DynamicSection p := ⟨needed,none,some original,none,none,none⟩
    if hp : p.lookup path = some "{FIRST + ":" + NEXT}".toUTF8 then
      if hn : p.lookup name = some "{NEW}".toUTF8 then
        let out := source.realizePathReplacement "{OLD}".toUTF8 "{NEW}".toUTF8
          "{FIRST + ":" + NEXT}".toUTF8 ⟨path,hp⟩ ⟨name,hn⟩
        unless out.val.needed.map Fin.val == #[{wanted}] && out.val.runpath.map Fin.val == some {path} do
          throw (IO.userError "computed indices differ")
        unless (p.findOffsetOf "{NEW}".toUTF8).isNone && (p.findOffsetOf "{FIRST + ":" + NEXT}".toUTF8).isNone do
          throw (IO.userError "ordinary boundary scan found a reserved suffix")
        let write := fun (b : ByteArray) (pos idx : Nat) =>
          (Writer.writeU64 idx.toUInt64).copySlice 0 b pos 8
        let mut emitted := write image {path_field} (out.val.runpath.map Fin.val).get!
        for (pos, idx) in fields.zip out.val.needed do emitted := write emitted pos idx.val
        unless fields.map (value emitted) == #[{wanted}] && value emitted {path_field} == {path} &&
            emitted.extract {pool_at} {pool_at + len(pool)} == bytes do
          throw (IO.userError "emitted readback")
        IO.FS.writeBinFile "pkg/bin/app" emitted
        return
  throw (IO.userError "original pool or referent")
''')
    subprocess.run([sdk / "lean", "--run", "Fixture.lean"], cwd=stage, env=env, check=True)
    changed = [i for i, (a, b) in enumerate(zip(image, app.read_bytes(), strict=True)) if a != b]
    allowed = {pos + j for pos in [path_field, *fields] for j in range(8)}
    assert set(changed) <= allowed
    moved = (stage / "pkg").rename(stage / "moved")
    observed = observe(moved)
    assert observed["provider"] == [59, "second/" + NEW] and observed["paths"] == [["RUNPATH", FIRST + ":" + NEXT]]
    assert observed["needed"] == [
        NEW if idx == old else pool[idx:pool.index(0, idx)].decode("ascii") for idx in orig]
    print(f"typed output changed {len(changed)} bytes and reached {observed['provider']}", flush=True)
    print(f"original pool {len(pool)} bytes, NEEDED {orig}, path {original_paths[0]}; "
          f"computed replacement {new} and path {path}", flush=True)


def main(sdk):
    here = Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory(prefix="patchelf-package-law-") as tmp:
        stage = Path(tmp)
        env = {"LEAN_PATH": tmp, "PATH": str(sdk) + os.pathsep + os.defpath, "LC_ALL": "C"}
        for mod in MODULES:
            source = Path(*mod.split(".")).with_suffix(".lean")
            path = stage / source
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes((here / source).read_bytes() if mod == "Composition" else
                             subprocess.check_output(["git", "show", f"{SOURCE}:lean/{source}"], cwd=here))
            subprocess.run([sdk / "lean", "-o", source.with_suffix(".olean"), source],
                           cwd=stage, env=env, check=True)
        check_original(sdk, stage, env)
        subprocess.run([sdk / "leanchecker", "--fresh", "Composition"], cwd=stage, env=env, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sdk_bin", type=Path)
    main(parser.parse_args().sdk_bin.resolve())
