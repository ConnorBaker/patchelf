import Patchelf.Elf.StackPlacement
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.ProgramTablePlacement Layout

def check (source input : ByteArray) (i off : Nat) : Except String (List Bool) := do
  let old ← view source
  let v ← view input
  let decode := fun bytes (w : View) => Decode.decodePhdrs bytes w.pht.pos w.segments.size
  let oldRows := decode source old
  let target := decode input v
  let some (base,pg,access) := sourceCoordinates oldRows target old.pht.pos (old.pht.pos+old.pht.len) none
    | throw "source coordinates"
  let some owner := target[i]? | throw "source owner"
  let endOff := owner.offset.val+owner.filesz.val
  let upper := roundUp endOff 4096
  let start := roundUp endOff 8
  let (shift,moved) ← makeRoom v input input ⟨endOff,upper-endOff⟩ pg
  let rows := decode moved v
  let len := v.pht.len
  let addr := base+off
  let stop := off+len
  let mappedEnd := owner.vaddr.val+owner.memsz.val
  let step := (off-start)/8
  let free := rows.zipIdx.all fun (h,j) => clear endOff stop h.offset.val h.filesz.val &&
    (h.type != PhType.PT_LOAD || clear mappedEnd (addr+len) h.vaddr.val h.memsz.val) &&
    (j == i || pageDisjoint pg addr (addr+len) h ||
      (h.flags == access && h.filesz.val != 0 && addr+len ≤ h.vaddr.val && h.vaddr.val == base+h.offset.val))
  return [shift > 0, owner.type == PhType.PT_LOAD, owner.flags == access, owner.filesz.val != 0,
    owner.filesz == owner.memsz, owner.vaddr.val == base+owner.offset.val,
    off == start+8*step, accessStable rows access pg addr (addr+len), addr+len ≤ roundUp mappedEnd 4096,
    addr+len ≤ 2^64, stop ≤ 2^64, stop-owner.offset.val < 2^64,
    owner.paddr.val+(off-owner.offset.val)+len ≤ 2^64, free,
    acceptsStartupOffset [(0,0x40)] off, acceptsStartupOffset [(0,0x40)] start]

def main (args : List String) : IO Unit := do
  let [old,compact] := args | throw (IO.userError "original compact")
  IO.println (repr (check (← IO.FS.readBinFile old) (← IO.FS.readBinFile compact) 2 0x940))
