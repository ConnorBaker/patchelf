import WireFrame
import Patchelf.Elf.ClassInterpRepair
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded InterpreterWire
def observe (bs : ByteArray) : Except String (List Bool) := do
  let t ← (parse bs).mapError reprStr
  let v ← view bs
  let s ← v.section bs ".interp"
  let path := "/lib///ld-linux-aarch64.so.1".toUTF8
  let ws : Words := [(s.file,path.push 0)]
  let some out ← v.rebindInterpreter? bs path | throw "direct route not reached"
  let fresh ← (parse out).mapError reprStr
  let h := t.elf.header
  let ds := Decode.decodeShdrs bs h.shoff.val h.shnum.toNat
  return [out == emit bs ws, t.elf.header.shoff.val == fresh.elf.header.shoff.val && t.elf.header.shnum == fresh.elf.header.shnum,
     decide (Licensed bs ws [⟨0,64⟩]),decide (Licensed bs ws (headers h.shoff.val h.shnum.toNat)),
     decide (h.shoff.val+h.shnum.toNat*64≤bs.size),
     !(ds.any fun s => s.type != Layout.ShType.SHT_NULL && s.type != Layout.ShType.SHT_NOBITS &&
       s.size.val != 0 && bs.size<s.offset.val+s.size.val),
     decide (declaredTableDisjoint h ds),decide (declaredSectionsDisjoint ds),
     (validateElfFileWithSupport fresh.elf (true,true) true).isOk,
     (validateImageSections out fresh.elf true).isOk]
#eval show IO Unit from do
 for (label,allowed) in [("ordinary",true),("empty",true),("occupied",false)] do
  let obs ← IO.ofExcept (observe (← IO.FS.readBinFile ("inputs/"++label)))
  let expected := [true,true,true,true,true,true,true,allowed,true,allowed]
  unless obs==expected do throw (IO.userError s!"unexpected {label} {obs}")
  IO.println s!"{label} {obs}"
