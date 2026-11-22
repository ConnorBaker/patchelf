import PrefixPublication
open Patchelf Elf CLI ClassView StoredNeeded EarlierRoot

def main (args : List String) : IO Unit := do
  let [original, target] := args | throw (IO.userError "expected original and emitted files")
  let src ← IO.FS.readBinFile original
  let out ← IO.FS.readBinFile target
  let v ← IO.ofExcept (view src)
  let table ← IO.ofExcept (v.section src ".dynamic")
  let contexts ← IO.ofExcept (active v src)
  let mut same := 0
  let mut total := 0
  for (page,roles) in contexts do
    for i in [:roles.length] do
      let span := ⟨table.addr,table.file.len⟩
      let a ← IO.ofExcept (observe src page i span)
      let b ← IO.ofExcept (observe out page i span)
      total := total+1
      if a == b then same := same+1
  IO.println (same,total)
