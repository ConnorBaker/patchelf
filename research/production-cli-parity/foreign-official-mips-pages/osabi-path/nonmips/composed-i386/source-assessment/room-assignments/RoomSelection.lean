import RoomEffect
open Patchelf Elf ClassView
open Patchelf.Research Growth ProductionInsertion
namespace PoolAppend
/-- The allocator keeps every original byte of the elected DYNAMIC table before
the subsequent deliberate STRTAB, STRSZ and inserted tag/value writes. -/
def inTable (table : Span) (i : Nat) := ∃ j : Fin table.len, i=table.pos+j.val

private theorem interval (p : Nat → Prop) (t : Span) :
    (∀ j, inTable t j → p j) ↔ ∀ i : Fin t.len, p (t.pos+i.val) := by
  constructor
  · exact fun h i => h _ ⟨i,rfl⟩
  · rintro h _ ⟨i,rfl⟩
    exact h i

private def decision (v src area page table) :
    Decidable (FitsGeometry v src area page (inTable table)) := by
  unfold FitsGeometry Origin.canMove ClassWrites.Fits
  simp only [interval]
  infer_instance

def loads (v : View) (src : ByteArray) (pool : ClassView.Section) :=
  let prog := fun i => v.format.field src v.format.program (v.phBase i)
  v.segments.zipIdx.filterMap fun (p,i) =>
    if p.kind==1 && pool.addr≥prog i .address && pool.addr+pool.file.len≤prog i .address+p.file.len &&
        p.file.pos+pool.addr==pool.file.pos+prog i .address then some i else none

structure Source (src text : ByteArray) where
  v : View
  viewRead : view src=.ok v
  dyn : ClassView.Section
  pool : ClassView.Section
  named : v.section src ".dynamic"=.ok dyn
  strings : v.section src ".dynstr"=.ok pool
  ds : Nat
  load : Nat
  index : uniqueIndex v.sections (·==pool) "dynamic string pool"=.ok ds
  owner : loads v src pool=#[load]

def Source.cut (o : Source src text) :=
  let p := o.v.format.field src o.v.format.program (o.v.phBase o.load)
  p .offset+p .fileSize
def Source.move (o : Source src text) : Move :=
  let f := o.v.format
  let p := f.field src f.program (o.v.phBase o.load)
  let pos := Layout.roundUp o.cut (max 1 (f.field src f.sectionTable (o.v.shBase o.ds) .alignment))
  let data := o.pool.file.bytes src ++ text.push 0
  ⟨o.ds,o.pool,⟨pos,data.size⟩,p .address+p .fileSize+pos-o.cut,data⟩
def Source.area (o : Source src text) : Span :=
  ⟨o.cut,o.move.file.pos+o.move.file.len-o.cut⟩

private def read (r : Except String α) : Except String {a // r=.ok a} :=
  match r with | .ok x => .ok ⟨x,rfl⟩ | .error e => .error e

def original (src text : ByteArray) : Except String (Source src text) := do
  let ⟨v,hv⟩ ← read (view src)
  let ⟨dyn,hd⟩ ← read (v.section src ".dynamic")
  let ⟨pool,hp⟩ ← read (v.section src ".dynstr")
  let ⟨ds,hi⟩ ← read (uniqueIndex v.sections (·==pool) "dynamic string pool")
  let #[load] := loads v src pool | throw "ambiguous mapping of dynamic string pool"
  if selected : loads v src pool=#[load] then return ⟨v,hv,dyn,pool,hd,hp,ds,load,hi,selected⟩
  throw "ambiguous mapping of dynamic string pool"

abbrev Room (o : Source src text) (page : Nat) (d : Nat) :=
  0<d ∧ ∃ out, makeRoom o.v src src o.area (max 1 page)=.ok (d,out) ∧
    Keeps out src (inTable o.dyn.file)

def Source.positive (o : Source src text) (page : Nat) :
    Except String {d // Room o page d} := do
  let page' := max 1 page
  letI := decision o.v src o.area page' o.dyn.file
  if g : FitsGeometry o.v src o.area page' (inTable o.dyn.file) then do
    let d := advance o.v src o.area page'
    if pos : 0<d then
      return ⟨d,pos,makeRoom_source o.v src src o.area page' _ rfl g⟩
    else throw "source admits zero-shift placement"
  else throw "insufficient original room geometry"
end PoolAppend
#print axioms PoolAppend.Source.positive
