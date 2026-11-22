import OriginalFamily
open Patchelf Elf ClassView MappedPathSet CLI
namespace TypedPlaced
deriving instance DecidableEq for DynEntry, StringTable, Symbol, SectionContent
/-- One reusable typed premise per original, before a path operand is supplied. -/
structure Family (e : ElfFile) (v : ValidElfFile) where
  i : Nat
  one : 0<v.dynstr.size
  zero : v.dynstr.bytes[0]?=some 0
  ref : (anchor e v).IsValid
  room : v.phdrs.size+1<UInt16.size
  hi : i<(anchor e v).sections.size
  pick : (anchor e v).dynstrIdx=some i
  separate : i≠(anchor e v).header.shstrndx.toNat
  old : (anchor e v).sections[i].content=.strtab (v.dynstr.toTable.appendPathBytes ByteArray.empty).toTable

def family? (e : ElfFile) (v : ValidElfFile) : Option (Family e v) := do
  let t := anchor e v
  match z : t.dynstrIdx with
  | none => none
  | some i =>
    if h : 0<v.dynstr.size ∧ v.dynstr.bytes[0]?=some 0 ∧ t.IsValid ∧ v.phdrs.size+1<UInt16.size then
      if hi : i<t.sections.size then
        if s : i≠t.header.shstrndx.toNat ∧ t.sections[i].content=.strtab (v.dynstr.toTable.appendPathBytes ByteArray.empty).toTable then
          return ⟨i,h.1,h.2.1,h.2.2.1,h.2.2.2,hi,z,s.1,s.2⟩
        else none
      else none
    else none

def Family.checked (f : Family e v) (o : Options) (s : PathNameSource) (raw : ByteArray) :
    Option (PLift ((layout o e s v raw).IsValid)) := do
  let dst := Adapter.toElfFile e (freshPath v raw)
  let next := (anchor e v).updateSectionContent f.i (.strtab (v.dynstr.toTable.appendPathBytes raw).toTable)
  if h : v.dynstr.findOffsetOf raw=none ∧ dst.sections.map rowRead=next.sections.map rowRead then
    return ⟨from_anchor o e s v raw f.one f.zero h.1 f.ref f.room f.i f.hi f.pick f.separate f.old h.2⟩
  else none
end TypedPlaced
#print axioms TypedPlaced.family?
#print axioms TypedPlaced.Family.checked
