import Patchelf.Elf.ClassPathSlot
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView

def main (args : List String) : IO Unit := do
  let text :: files := args | throw (IO.userError "text original files")
  for file in files do
    let src ← IO.FS.readBinFile file
    let some folder := (System.FilePath.mk file).parent | throw (IO.userError "case folder")
    let published ← IO.FS.readBinFile (folder / "B")
    let pureOut := setClassPath src text.toUTF8 false none 4096 false
    let outcome := match pureOut with
      | .error e => "error " ++ e
      | .ok out => s!"pure==B={out == published}"
    let hdr := do
      let v ← view src
      discard <| StoredRunpath.prepare v src text.toUTF8
    IO.println (String.intercalate "\t" [folder.fileName.getD "",
      s!"prepare={reprStr hdr}",outcome])
