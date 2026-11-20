import Patchelf.CLI.Flags
open Patchelf.Elf ClassView Patchelf.CLI

def main (args : List String) : IO Unit := do
  let [source,request,run,forced] := args | throw <| IO.userError "need clean,request and published files"
  let src ← IO.FS.readBinFile source
  let raw ← IO.FS.readBinFile request
  let groups ← IO.ofExcept (retainedNotes src)
  for (force,file) in [(false,run),(true,forced)] do
    let output ← IO.FS.readBinFile file
    match setClassPath src raw force none 4096 false with
    | .ok out =>
      IO.println s!"forced={force} first=setClassPath publishedMatch={out==output} valid={(validateBytes out).isOk} notes={((NoteFrame.common groups).check out).isOk}"
    | .error msg => IO.println s!"forced={force} setClassPath refused {msg}"
