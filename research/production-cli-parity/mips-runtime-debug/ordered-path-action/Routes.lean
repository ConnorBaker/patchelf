import Patchelf.Elf.ClassPathSlot
open Patchelf.Elf Patchelf.Elf.ClassView
def route (s : ByteArray) (text : ByteArray) (force : Bool) : Except String String := do
  let v ← view s
  let tag := if force then 15 else 29
  let fit := replaceSlot s text force 4096 (versionedMips := true)
  let mode := mipsPathMode v s text tag
  let cleaned := mipsPathSource v s false
  let grow := cleaned >>= fun c => insertDynamicString c text tag false none 4096 false true (mipsPath := true)
  let actual := setClassPath s text force none 4096 false
  let pos := fun (x : Except String ByteArray) => (x.toOption.isSome, x.toOption.any (fun b => actual.toOption==some b))
  return s!"requestBytes={text.size},fit={pos fit},mode={pos mode},growWriter={pos grow},actualSize={actual.toOption.map (·.size)}"
def main (args : List String) : IO Unit := do
  for f in args do
    let src ← IO.FS.readBinFile f
    for (t,b) in [("/x".toUTF8,true),("/nonexistent".toUTF8,false),("/relocated/provider/lib-dir".toUTF8,true)] do
      IO.println s!"{System.FilePath.fileName f} {repr (route src t b)}"
