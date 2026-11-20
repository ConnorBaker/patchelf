import Patchelf.Elf.PrintedRunpath

open Patchelf.Elf Patchelf.Elf.ClassView

def render (seen : Except String ByteArray) : String :=
  match seen with
  | .ok b => reprStr (b.data.map UInt8.toNat)
  | .error why => "error " ++ why

def main (files : List String) : IO Unit := do
  for file in files do
    let src ← IO.FS.readBinFile file
    let refs := fun (r : Array (Nat × ByteArray)) => (PrintPath.selected r).getD {}
    let full := (StoredRunpath.observe src).map (refs ∘ Prod.fst)
    let named := (view src >>= (·.dynamicStrings src)).map refs
    let mapped := (view src >>= (runtimeStrings · src)).map refs
    let direct := do
      let r ← (← view src).directStringRole src "origin" "coord" "missing"
      PrintPath.fromPool (r.pool.bytes src) r.rows
    let conflict := do
      let v ← view src
      let chosen ← PrintPath.linked src v
      if !v.segments.any (·.kind == 2) then return chosen.getD {}
      let runtime ← direct
      unless chosen == some runtime do throw "selected paths disagree"
      return runtime
    let fmt := fun x => (render x).replace "\t" " "
    IO.println <| String.intercalate "\t" ([((System.FilePath.mk file).fileName.getD file)] ++
      [full,named,mapped,direct,conflict,(PrintPath.read src).map (·.getD {})].map fmt)
