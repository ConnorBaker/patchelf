import Patchelf.Elf.MappedPathSet
open Patchelf.Elf.ClassView MappedPathSet
def main (args : List String) : IO Unit := do
  let [first, second] := args | throw (IO.userError "two consumer files required")
  let a ← IO.FS.readBinFile first
  let b ← IO.FS.readBinFile second
  let some s ← IO.ofExcept (pathNameSource a) | throw (IO.userError "source")
  let some t ← IO.ofExcept (pathNameSource b) | throw (IO.userError "target")
  unless normalize t.meaning == normalize s.meaning && policies t == policies s do
    throw (IO.userError "independent path/name readings differ")
  let path := (checkElected a s t "$ORIGIN".toUTF8 false b).map (fun _ => ())
  IO.ofExcept (PathVersionNeeds.check a s b t)
  for (label, obs) in [("relocations",retainRuntimeRelocations a b), ("retained",retainChanged a b), ("path",path)] do
    match obs with
    | .error "path edit changes runtime relocations" => IO.println s!"{label} distinguished the two files"
    | other => throw (IO.userError s!"{label}: unexpected {repr other}")
