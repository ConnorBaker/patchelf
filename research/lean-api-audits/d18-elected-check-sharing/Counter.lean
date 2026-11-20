import Patchelf.Elf.MappedPathSet
open Patchelf.Elf ClassView MappedPathSet

def main (args : List String) : IO UInt32 := do
  let [file] := args | return 2
  let src ← IO.FS.readBinFile file
  let .ok (some actual) := pathNameSource src | throw (IO.userError "missing role")
  let fake := {actual with view := {actual.view with sections := #[]},symbols := #[],linked := #[],worlds := []}
  let out := src.push 0
  let old := checkElected src fake fake ⟨#[]⟩ false out
  let naive := checkRead src fake fake ⟨#[]⟩ false out
  IO.println s!"original={repr (old.map fun _ => ())} naiveReuse={repr (naive.map fun _ => ())}"
  return if old.isOk && !naive.isOk then 0 else 1
