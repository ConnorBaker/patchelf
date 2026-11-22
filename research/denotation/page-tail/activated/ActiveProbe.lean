import Patchelf.Elf.MappedPathSet
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.ClassView.MappedPathSet

def read (src : ByteArray) (mode : ProgramTableUse) : Except String (List (Nat × Nat)) := do
  let some s ← pathNameSourceFor mode src | throw "no source"
  let (_,ws) ← initialObjectsAt src s
  let mut result := []
  for (page,rs) in ws do
    let [(_,actual)] := rs | throw "expected a single activation"
    let [(0,_,none,1,data)] := actual | throw "expected a single elected object"
    let byte : UInt8 := (data[0]?.bind (·[0]?)).getD 0
    result := result ++ [(page,byte.toNat)]
  return result

def main (args : List String) : IO Unit := do
  if let ["--check",file,text,output] := args then
    let src ← IO.FS.readBinFile file
    let dst ← IO.FS.readBinFile output
    let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "no original")
    match check src s text.toUTF8 true dst with
    | .ok bytes => IO.println s!"check={bytes == dst}"
    | .error e => IO.println s!"check refused: {e}"
    return
  for f in args do
    let src ← IO.FS.readBinFile f
    IO.println s!"{f} main={← IO.ofExcept (read src .linuxMain)} glibc={← IO.ofExcept (read src .glibcOpened)}"
