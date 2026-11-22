import Patchelf.CLI.Flags
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView
def status (r : Except String Unit) := match r with
  | .ok _ => "ok"
  | .error e => e
def compare (src out : ByteArray) : Except String String := do
  let some so ← pathNameSource src | throw "missing source pathNameSource"
  let ov ← view out
  let tails ← InitialLoadTail.acquire so.view src
  let objects := Patchelf.CLI.checkTypedAddition src so ["$ORIGIN/libaudit917.so".toUTF8] out
  let held := InitialLoadTail.retain tails ov out
  return s!"{status objects}\t{status held}"
def main (args : List String) : IO Unit := do
  for (i,f) in args.zipIdx.map Prod.swap do
    let src ← IO.FS.readBinFile f
    for n in ["old","up"] do
      let file := s!"previous/{i}-{n}"
      if ← System.FilePath.pathExists file then
        let out ← IO.FS.readBinFile file
        IO.println s!"{i}\t{n}\t{(compare src out).toOption.getD "acquire refused"}"
