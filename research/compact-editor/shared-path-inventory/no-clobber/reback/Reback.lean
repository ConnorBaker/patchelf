import Editor.Dynamic

namespace Reback

open Editor
open Header (Area Entry Writes)

private def check (test : Bool) (why : String) : Except String Unit :=
  unless test do throw why

/-- Give the LOAD backing the active table independent file storage. All original
    LOAD addresses, extents, permissions, ordering and RELRO boundaries stay fixed. -/
private def rebackAt (src : ByteArray) (site : Section.Site) (programs : Section.Table) : Except String ByteArray := do
  let f := Header.format src
  let (pt,ps) := programs
  let (st,ss) := site.table
  let dyn := site.entry
  let [l] := ps.toList.filter (fun p => p.kind == 1 && p.file.covers dyn.file &&
    p.va+dyn.file.pos == dyn.va+p.file.pos) | throw "no single DYNAMIC owner"
  let some page := Header.pageSizes.reverse.find? (Header.compatible ps) | throw "no page world"
  let align := max page l.alignment
  check (align ≤ 0x1000000 && align &&& (align-1) == 0 && l.file.len ≤ l.extent) "unsupported alignment or LOAD extent"
  let beginAt := l.file.pos/page*page
  let endFile := (l.file.stop+page-1)/page*page
  let shift := (src.size-beginAt+align-1)/align*align
  check (beginAt+shift ≥ src.size && endFile+shift < f.limit) "new backing exceeds address width"
  let mut fields : Writes := []
  for (program,rows) in [(true,ps),(false,ss)] do
    for q in rows do
      let allocated := program || ((← f.read src (q.base+8) f.width) &&& 2 != 0)
      if allocated && (Area.mk l.va l.extent).covers ⟨q.va,q.extent⟩ &&
         q.file.pos+l.va == q.va+l.file.pos && (!program || q.kind != 1 || q.base == l.base) &&
         ((!program && q.kind == 8) || l.file.covers q.file) then
        check (q.alignment == 0 || shift%q.alignment == 0) "row alignment differs"
        fields := f.putWord q.base (f.rowOffset program) (q.file.pos+shift) :: fields
      else
        check ((!program && q.kind == 8) || !q.file.overlaps l.file) "partial/shared source-file owner"
  let some support := Dynamic.memorySupport src ps ss (some dyn) | throw "uninspected original readers"
  let metadata := [Area.mk 0 f.headerSize,pt,st]
  let declared := (ss.toList.filter (·.kind != 8)).map (·.file) ++
                  (ps.toList.filter (fun p => p.kind != 1 && p.kind != 6)).map (·.file)
  check (metadata.all (!l.file.overlaps ·) && Header.preserves src declared fields)
    "changed header field has another reader"
  let chunk := src.extract beginAt endFile
  let zero := fun n => ByteArray.mk (Array.replicate n 0)
  let shadow := Header.emit src fields ++ zero (beginAt+shift-src.size) ++ chunk ++ zero (endFile-beginAt-chunk.size)
  let (fresh,(_,after)) ← Dynamic.prefixSite shadow
  -- Some DSO loaders leave the rest of a file page visible past a short BSS.
  let fileTails := after.map fun p =>
    if p.kind == 1 && p.file.len < p.extent && p.va+p.extent ≤ (p.va+p.file.len+page-1)/page*page
    then {p with file := {p.file with len := p.extent}} else p
  check (Header.pageSizes.all (fun q => Header.compatible ps q == Header.compatible after q) &&
    Header.preserves src (Header.fileReaders fileTails support.ranges) fields) "changed mapped header reading"
  check (fresh.entry.va == dyn.va && fresh.entry.file == ⟨dyn.file.pos+shift,dyn.file.len⟩ &&
    fresh.entry.file.bytes shadow == dyn.file.bytes src) "fresh active table differs"
  return shadow

def copyLoad (src : ByteArray) : Except String (Area × ByteArray) := do
  let (site,programs) ← Dynamic.prefixSite src
  return (site.entry.file, ← rebackAt src site programs)

/-- Read the requested insertions, all retained operand words, and the complete
    source section including the first NULL's operand and all dormant cells. -/
def Meaning (src out : ByteArray) (tag : Nat) (names : List ByteArray) : Prop :=
  Dynamic.Prepended src out tag names (tag == 14) ∧ ∃ site,
    Dynamic.prefixSite src = .ok site ∧ site.1.entry.file.bytes out = site.1.entry.file.bytes src

def prependChecked (src : ByteArray) (tag : Nat) (names : List ByteArray) (page : Option Nat := none) :
    Except String {out // Meaning src out tag names} := do
  check (tag == 1 || tag == 14 && names.length == 1 && (← Dynamic.soname src).isNone)
    "requires first SONAME or NEEDED"
  let ⟨site,hs⟩ ← Dynamic.witness (Dynamic.prefixSite src)
  let shadow ← rebackAt src site.1 site.2
  let out ← Dynamic.prependChecked shadow tag names page (tag == 14)
  let ⟨before,hb⟩ ← Dynamic.witness (Dynamic.observe src)
  let ⟨now,hn⟩ ← Dynamic.witness (Dynamic.observe shadow)
  let ⟨ops,ho⟩ ← Dynamic.witness (Dynamic.retainedOperands src)
  let ⟨ops',hp⟩ ← Dynamic.witness (Dynamic.retainedOperands shadow)
  if h : before = now ∧ ops = ops' ∧
      site.1.entry.file.bytes out.val = site.1.entry.file.bytes src then
    return ⟨out.val, by
      obtain ⟨old,words,ha,hx,hc,hd⟩ := out.property
      rw [hn] at ha
      rw [hp] at hc
      exact ⟨⟨old,words,hb.trans (congrArg Except.ok h.1) |>.trans ha,hx,
        ho.trans (congrArg Except.ok h.2.1) |>.trans hc,hd⟩,site,hs,h.2.2⟩⟩
  else throw "reback changed source names, operands or complete original DYNAMIC extent"

def prepend (src : ByteArray) (tag : Nat) (name : ByteArray) : Except String ByteArray :=
  Subtype.val <$> prependChecked src tag [name]

end Reback
