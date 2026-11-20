import Patchelf.Elf.ClassPathSlot
open Patchelf.Elf Patchelf.Elf.ClassView
private def report (label : String) (bs : ByteArray) : IO Unit := do
  let v ← IO.ofExcept (view bs)
  let pool ← IO.ofExcept (v.section bs ".dynstr")
  IO.println s!"{label}.sectionPool={pool.addr}/{pool.file.pos}/{pool.file.len}"
  IO.println s!"{label}.backing={repr (v.backing bs pool.addr pool.file.len)}"
  match StoredRunpath.read bs with
  | .error e => IO.println s!"{label}.freshRead.error={e}"
  | .ok (r,_) => IO.println s!"{label}.freshRead.ok={r.names.size}symbols/{r.rows.length}rows pool={r.head.pool.file.pos}"
def main (args : List String) : IO Unit := do
  let [input,output] := args | throw (IO.userError "PUBLIC_TARGET MUTATED_COPY")
  let bs ← IO.FS.readBinFile input
  let v ← IO.ofExcept (view bs)
  let pool ← IO.ofExcept (v.section bs ".dynstr")
  let f := v.format
  unless f.field bs f.program (v.phBase 9) .kind == 4 do throw (IO.userError "expected NOTE row9")
  let mut alias := bs
  for (slot,value) in [(Slot.kind,1),(.flags,6),(.offset,pool.file.pos),(.address,pool.addr),
      (.physicalAddress,pool.addr),(.fileSize,pool.file.len),(.memorySize,pool.file.len),(.alignment,65536)] do
    alias ← IO.ofExcept (f.put alias f.program (v.phBase 9) slot value)
  unless alias.extract v.sht.pos (v.sht.pos+v.sht.len) == bs.extract v.sht.pos (v.sht.pos+v.sht.len) do
    throw (IO.userError "SHT changed")
  unless pool.file.bytes alias == pool.file.bytes bs do throw (IO.userError "pool changed")
  IO.FS.writeBinFile output alias
  report "normal" bs
  report "duplicate" alias
