import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.CLI

/-- The source and the emitted file are independently parsed from bytes. -/
private def meanings (bytes : ByteArray) := do
  let v ← ClassView.view bytes
  let sections ← v.dynamicStrings bytes
  let runtime ← ClassView.runtimeStrings v bytes
  ClassView.need (sections == runtime) "section and runtime interpretations differ"
  return sections

def main (args : List String) : IO Unit := do
  let [file, requested, dest] := args | throw <| IO.userError "usage: Observe ELF REQUEST NEW-OUTPUT"
  if ← System.FilePath.pathExists dest then throw <| IO.userError "output already exists"
  let input ← IO.FS.readBinFile file
  let refs ← IO.ofExcept (meanings input)
  unless !refs.any (fun (tag,_) => tag == 15 || tag == 29) do throw <| IO.userError "source path present"
  let cmd := ["--set-rpath",requested,"--output",dest,file]
  let code ← runFlags cmd
  unless code == 0 do throw <| IO.userError "public command failed"
  let output ← IO.FS.readBinFile dest
  let effect ← IO.ofExcept (meanings output)
  unless effect == refs.push (29,requested.toUTF8) do throw <| IO.userError "path/retained references differ"
  unless input == (← IO.FS.readBinFile file) do throw <| IO.userError "source file changed"
  let describe := fun (items : Array (Nat × ByteArray)) =>
    items.map fun (tag,s) => (tag, String.fromUTF8? s)
  IO.println s!"argv={repr cmd} status={code} source={repr (describe refs)} emitted={repr (describe effect)}"
  match ClassView.setClassPath input requested.toUTF8 false none 4096 false with
  | .ok candidate =>
    unless candidate == output && (parse input).isOk && (validateBytes output).isOk do
      throw <| IO.userError "candidate/public bytes or validation differ"
    IO.println s!"class candidate equals published bytes; extent {input.size}→{output.size}"
  | .error why => IO.println s!"class candidate refused: {why}; published via subsequent dispatch"
