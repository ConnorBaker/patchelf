import SourcePlanImage
import ForcedRun
open Patchelf.Elf.StoredNeeded

def main (args : List String) : IO Unit := do
  let [file,request,expected] := args | throw (IO.userError "three paths")
  let src ← IO.FS.readBinFile file
  let text ← IO.FS.readBinFile request
  let ⟨ws,t,_⟩ ← IO.ofExcept (SourcePlanImage.qualify src text (OriginalComparison.ForceCLI.singleOptions "out" false))
  unless emit src ws == (← IO.FS.readBinFile expected) do throw (IO.userError "native bytes differ")
  IO.println s!"original-composed cache+path: {ws.length} source words; {t.linked.size} linked, {t.worlds.length} worlds; native bytes match"
