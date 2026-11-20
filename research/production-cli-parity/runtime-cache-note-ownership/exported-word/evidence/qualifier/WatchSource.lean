import EqualFixed
open OriginalComparison.EqualMode Patchelf.Elf ClassView
def main (args : List String) : IO Unit := do
  let [file,req] := args | throw (IO.userError "FILE REQUEST")
  let src ← IO.FS.readBinFile file
  let bytes ← IO.FS.readBinFile req
  let some text := String.fromUTF8? bytes | throw (IO.userError "invalid request")
  unless text.toUTF8 == bytes do throw (IO.userError "not exact UTF-8")
  let r ← IO.ofExcept (pathNameSource src)
  IO.println s!"role paths={repr (r.map fun s => s.linked.map fun x => MappedPathSet.paths x.strings)}"
  for (name,result) in [("forced fixedCommand", (fixedCommand src text "chosen output" file).map fun _ => ()),
       ("forced command", (command src text "chosen output" file ⟨197912,99⟩ 53 45).map fun _ => ())] do
    IO.println s!"{name}: {repr result}"
