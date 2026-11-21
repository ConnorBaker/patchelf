import Patchelf.Elf.ClassPathSlot
open Patchelf Elf ClassView
private def why (x : Except String α) := match x with | .ok _ => "success" | .error reason => reason
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "original")
  let src ← IO.FS.readBinFile file
  let text := "/nonexistent:$ORIGIN/libs".toUTF8
  let v ← IO.ofExcept (view src)
  let f := v.format
  let syms ← IO.ofExcept (v.section src ".dynsym")
  let refs ← IO.ofExcept (v.dynamicStrings src)
  let oldInsert := insertDynamicString src text 15 false none 4096 false true
  let previous := do
    let out ← oldInsert
    retainedPathStorage v (← view out) src out
  IO.println ("source",linuxMips32 src,appendedPath refs 15 text,text.size,syms.file.len,f.symbol.size)
  IO.println ("fitting",why (replaceSlot src text true 4096 (versionedMips := true)))
  IO.println ("older insertion",why oldInsert,"with retained-storage check",why previous)
  IO.println ("reached growth",why (mipsGrowthWith src text 15 (fun b => insertDynamicString b text 15 false none 4096 false true (mipsPath := true))))
