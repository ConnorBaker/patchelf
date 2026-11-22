import Patchelf.CLI.Flags
open Patchelf Elf ClassView MappedPathSet Encoder
def main (args : List String) : IO Unit := do
  let [left,right] := args | throw (IO.userError "two files")
  let a ← IO.FS.readBinFile left
  let b ← IO.FS.readBinFile right
  let observe := fun file => do
    let .ok pe := parse file | throw "typed parse"
    let some i := pe.elf.dynamicIdx | throw "typed dynamic"
    let some ds := pe.elf.dynamic | throw "typed rows"
    let some roles ← pathNameSource file | throw "no name roles"
    let some owner := roles.view.sections[i]? | throw "no wire owner"
    let some role := roles.linked[0]? | throw "no linked role"
    return (encodeBody pe.elf,ds.map DynEntry.write,owner.file,role.extent,role.rows)
  let .ok (x,typed,old,linked,rows) := observe a | throw (IO.userError "left")
  let .ok (y,typed',new,linked',rows') := observe b | throw (IO.userError "right")
  IO.println s!"same typed rows {typed==typed'} / same typed encoding {x==y}"
  IO.println s!"linked rows equal {rows==rows'} / extent {linked.len} to {linked'.len}"
  IO.println s!"declared span {old.len} to {new.len} / backing equal {old.bytes a==new.bytes b}"
