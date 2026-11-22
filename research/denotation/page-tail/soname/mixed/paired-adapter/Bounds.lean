import Patchelf.Elf.Parser
import Patchelf.Elf.Adapter

open Patchelf.Elf

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "source")
  let src ← IO.FS.readBinFile file
  let pe ← IO.ofExcept ((parse src).mapError reprStr)
  let t ← IO.ofExcept ((Adapter.ofElfFile pe.elf).mapError reprStr)
  let some original := pe.elf.dynamic | throw (IO.userError "missing DYNAMIC")
  for text in ["z","aaaaaaXlonger"] do
    let ds := Adapter.mkStringSection ⟨(ByteArray.mk #[0] ++ text.toUTF8).push 0⟩
    let some offset := ds.findOffsetOf text.toUTF8 | throw (IO.userError "new pool is malformed")
    let goal := (DynamicSection.empty ds).setSonameOff offset
    let typed : ValidElfFile := { t with dynstr := ds, dynsym := some ⟨#[]⟩, dynamic := some goal }
    let candidate := Adapter.toElfFile pe.elf typed
    let some rows := candidate.dynamic | throw (IO.userError "missing result")
    let old := original.filter (·.tag == .soname)
    let sons := rows.filter (·.tag == .soname)
    let names := sons.map fun r => (ds.toTable.lookup r.value.toNat).map String.fromUTF8?
    IO.println s!"size={ds.size} old={repr (old.map DynEntry.value)} out={repr (sons.map DynEntry.value)} names={repr names} parse={repr ((DynamicSection.parseFrom ds rows).map (fun _ => ()))} actual={(Adapter.ofElfFile candidate).isOk}"
