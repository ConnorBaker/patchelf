import Patchelf.Elf.ClassPathSlot
open Patchelf Elf ClassView
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "ELF source")
  let raw ← IO.FS.readBinFile file
  let out ← IO.ofExcept (setClassPath raw "/nonexistent:$ORIGIN/libs".toUTF8 true none 4096 false)
  let v ← IO.ofExcept (view out)
  let vers ← IO.ofExcept (v.section out ".gnu.version")
  let ordinal := 11
  let pos := vers.file.pos+2*ordinal
  unless v.format.read out pos 2==2 do throw (IO.userError "different selected ordinal")
  let changed := out.set! (pos+v.format.digit 2 0) 3
  let a ← IO.ofExcept (mipsPathVersions out)
  let b ← IO.ofExcept (mipsPathVersions changed)
  unless a.1==b.1 && a.2.2==b.2.2 && a.2.1.length==b.2.1.length do throw (IO.userError "unpaired origin")
  let mut observed := 0
  for ((page,names,req,defs,exp,bindings),(page',names',req',defs',exp',other)) in a.2.1.zip b.2.1 do
    unless page==page' && names==names' && req==req' && defs==defs' && exp==exp' && bindings != other do
      throw (IO.userError "mutation did not isolate VERSYM")
    observed := observed+bindings.length
  IO.println (ordinal,pos,observed)
