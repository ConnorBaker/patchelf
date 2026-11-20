import SharedEffects
open Patchelf.Elf.StoredNeeded
def main (args : List String) : IO Unit := do
  let [file,request,expected] := args | throw (IO.userError "three paths")
  let src ← IO.FS.readBinFile file
  let text ← IO.FS.readBinFile request
  let ⟨ws,t,_⟩ ← IO.ofExcept (SourcePlanImage.effects src text "out")
  unless emit src ws == (← IO.FS.readBinFile expected) do throw (IO.userError "native bytes differ")
  IO.println s!"{ws.length} original words; registered object values/relocations across both actions; {t.worlds.length} worlds; native bytes match"
