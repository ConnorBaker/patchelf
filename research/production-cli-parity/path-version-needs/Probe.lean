import Patchelf.CLI.PathOccurrences
open Patchelf.Elf ClassView

def main (args : List String) : IO Unit := do
  let [input,output,operand] := args | throw (IO.userError "INPUT OUTPUT OPERAND")
  let src ← IO.FS.readBinFile input
  let dst ← IO.FS.readBinFile output
  let raw ← IO.FS.readBinFile operand
  let some before ← IO.ofExcept (pathNameSource src) | throw (IO.userError "no source roles")
  let some after ← IO.ofExcept (pathNameSource dst) | throw (IO.userError "no target roles")
  IO.println s!"worlds={before.worlds.map fun (p,rs) => (p,rs.length)}"
  match PathVersionNeeds.atSource src before with
  | .error e => IO.println ("source="++e)
  | .ok old =>
    IO.println s!"sectionRoots={old.1.map List.length}"
    match PathVersionNeeds.atSource dst after with
    | .error e => IO.println ("target="++e)
    | .ok fresh => IO.println s!"versionMeaningEqual={old==fresh}"
  match Patchelf.CLI.PathOccurrences.check src before raw false dst with
  | .error e => IO.println ("check="++e)
  | .ok _ => IO.println "check=ok"
