import Patchelf.Elf.ClassPathSlot
import Patchelf.Elf.StoredRunpathStop
open Patchelf.Elf Patchelf.Elf.ClassView

def save (dest : System.FilePath) (r : Except String ByteArray) : IO String := do
  match r with
  | .error e => return "error " ++ e
  | .ok b =>
    IO.FS.writeBinFile dest b
    return "ok"

def main (args : List String) : IO Unit := do
  let out :: files := args | throw (IO.userError "out files")
  for filename in files do
    let f : System.FilePath := filename
    let bs ← IO.FS.readBinFile f
    let v ← IO.ofExcept (view bs)
    let text := "GLIBCXX_3.4.32".toUTF8
    let prepared := match StoredRunpath.prepare v bs text with
      | .ok _ => "ok" | .error e => "error " ++ e
    let some name := f.parent >>= (·.fileName) | throw (IO.userError "case directory required")
    let dest := System.FilePath.mk out / name
    IO.FS.createDirAll dest
    let set := setClassPath bs text false none 4096 false
    let remove := StoredRunpath.removePreferred bs
    IO.println (String.intercalate "\t" [name,prepared,← save (dest/"set") set,← save (dest/"remove") remove])
