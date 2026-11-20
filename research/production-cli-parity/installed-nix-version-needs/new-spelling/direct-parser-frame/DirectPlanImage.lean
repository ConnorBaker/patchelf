import SlotCap
import ImageFrame
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.CLI
open DirectFitting
namespace DirectParser

def modeled (e : ElfFile) (i : Nat) (bs text : ByteArray) (ix n : Nat) :=
  e.updateSectionContent i (.strtab ⟨rewritePathRange bs ix (ix+n) text⟩)

structure Coordinates (q : SlotPlan opts src text e) (i ix n : Nat) : Prop where
  header : Parse.parseHeader src = .ok e.header
  original : parseImage src = .ok e
  row : i < (rows src e.header).size
  kind : ((rows src e.header)[i]'row).type = Layout.ShType.SHT_STRTAB
  area : q.area = field ((rows src e.header)[i]'row)
  pool : q.area.bytes src = q.tv.dynstr.bytes
  backed : q.area.pos+q.area.len ≤ src.size
  inside : ix+n < q.area.len
  start : q.slot.span.pos = q.area.pos+ix
  stop : q.slot.stop = n
  frame : Frames src [(q.slot.span,q.slot.bytes)] e.header i

theorem Coordinates.image (q : SlotPlan opts src text e) (c : Coordinates q i ix n) :
    parseImage (emit src [(q.slot.span,q.slot.bytes)]) = .ok (modeled e i q.tv.dynstr.bytes text ix n) := by
  have old := c.original
  unfold parseImage at old
  rw [c.header] at old
  change Except.ok (ε:=ParseError) (base src e.header) = .ok e at old
  injection old with eq
  have fit := (q.slot.licensed.1 (q.slot.span,q.slot.bytes) (by simp)).1
  change q.slot.span.pos+q.slot.span.len ≤ src.size at fit
  have cap := q.bound
  simp only [Span.bytes,ByteArray.size_extract] at cap
  have shorter := DirectFitting.cap_emit src text q.slot.bytes q.slot.span q.slot.stop fit (by omega) q.patch
  have projected := Patchelf.Research.PathRange.emit_pool src text q.area ix n c.backed c.inside
  have pool : (field ((rows src e.header)[i]'c.row)).bytes (emit src [(q.slot.span,q.slot.bytes)]) =
      rewritePathRange q.tv.dynstr.bytes ix (ix+n) text := by
    rw [←c.area,shorter,c.start,c.stop,←c.pool]; exact projected
  have img := c.frame.image c.header c.row c.kind (p:=StringTable.mk _) pool
  rw [eq] at img
  exact img

private def ok (x : Prop) [Decidable x] : Option (PLift x) := if h : x then some ⟨h⟩ else none

def coordinates? (q : SlotPlan opts src text e) (i ix n : Nat)
    (header : Parse.parseHeader src = .ok e.header) (parsed : parseImage src = .ok e) :
    Option (PLift (Coordinates q i ix n)) := do
  let ⟨row⟩ ← ok (i < (rows src e.header).size)
  let sh := (rows src e.header)[i]'row
  let ⟨kind⟩ ← ok (sh.type = Layout.ShType.SHT_STRTAB)
  let ⟨coords⟩ ← ok (q.area.pos = (field sh).pos ∧ q.area.len = (field sh).len)
  have area : q.area = field sh := by
    have ext (a b : Span) (x : a.pos=b.pos) (y : a.len=b.len) : a=b := by cases a; cases b; simp_all
    exact ext _ _ coords.1 coords.2
  let ⟨pool⟩ ← ok (q.area.bytes src = q.tv.dynstr.bytes)
  let ⟨g⟩ ← ok (q.area.pos+q.area.len ≤ src.size ∧ ix+n < q.area.len ∧
    q.slot.span.pos = q.area.pos+ix ∧ q.slot.stop=n)
  let ⟨frame⟩ ← frames? src [(q.slot.span,q.slot.bytes)] e.header i
  return ⟨⟨header,parsed,row,kind,area,pool,g.1,g.2.1,g.2.2.1,g.2.2.2,frame⟩⟩

end DirectParser
#print axioms DirectParser.Coordinates.image
