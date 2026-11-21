import Dispatch
import OriginalRel
import OriginalFinish
open Patchelf Elf ClassView Fields Fields.Columns
namespace Patchelf.Research.Growth
def observe (r : Except String α) : Except String {x // r=.ok x} :=
  match r with | .ok x => .ok ⟨x,rfl⟩ | .error e => .error e
private def present (r : Option α) (why : String) : Except String {x // r=some x} :=
  match r with | some x => .ok ⟨x,rfl⟩ | none => .error why
def evidence (why : String) (P : Prop) [Decidable P] : Except String (PLift P) :=
  if h : P then .ok ⟨h⟩ else .error why

def sourceDispatch (v : View) (src raw : ByteArray) : Except String (Outer.Source v src raw) := do
  let ⟨refs,names⟩ ← observe (v.dynamicStrings src)
  let ⟨dyn,dy⟩ ← observe (v.section src ".dynamic")
  let ⟨pool,st⟩ ← observe (v.section src ".dynstr")
  let ⟨rs,rd⟩ ← observe (v.format.rows src dyn.file)
  let ⟨i,row⟩ ← observe (replacementRow rs ⟨pool.file.bytes src⟩ none raw)
  let ⟨old,name⟩ ← present ((StringTable.mk (pool.file.bytes src)).lookup
    (v.format.field src v.format.dynamic (dyn.file.pos+i*v.format.dynamic.size) .value)) "original path"
  let ⟨ix,selected⟩ ← observe (uniqueIndex v.sections (·.kind==11) "dynamic symbol table")
  let ⟨table,pos⟩ ← present v.sections[ix]? "original symbol table"
  let ⟨h⟩ ← evidence "source fast-path conditions" (old.size<raw.size ∧ v.format.field src v.format.header 0 .machine≠3 ∧
    refs.any (fun (t,_) => t==15 || t==29)=true ∧ linuxMips32 src=true ∧ table.file.len≠v.format.symbol.size)
  return ⟨⟨dyn,pool,rs,i,old,dy,st,rd,row,name,h.1,h.2.1⟩,refs,names,h.2.2.1,h.2.2.2.1,ix,table,selected,pos,h.2.2.2.2⟩

abbrev KeptRoots (src b raw : ByteArray) (o : Origins) (early : Outer.Source o.v src raw) :=
  ∀ r∈early.rows, pathTag r.1=false → stringRefTag r.1=true →
    (StringTable.mk (early.pool.file.bytes src)).lookup r.2=(StringTable.mk (o.pool.file.bytes b)).lookup r.2

/-- Across the original path scrub, only nonpath string roots need to keep their
spelling. Both source pools interpret a changed path directly from the counted
request; their old path storage may differ. -/
def retainedAfterScrub (o : Origins) (src b raw : ByteArray) (refs : Array Ref)
    (layout : SourceLayout o b raw refs page) (early : Outer.Source o.v src raw) :
    Except String (PLift (KeptRoots src b raw o early ∧ changed refs (visibleText raw)=changed early.refs (visibleText raw))) := do
  let ⟨rows,rd⟩ ← observe (o.f.rows b o.dyn.file)
  let ⟨shapes⟩ ← evidence "source DYNAMIC rows or kind changed" (early.rows=rows ∧ early.dyn.kind≠8 ∧ o.dyn.kind≠8)
  let old := early.pool.file.bytes src
  let copied := o.pool.file.bytes b
  let ⟨kept⟩ ← evidence "selected original nonpath name changed" (∀ r∈early.rows,
    pathTag r.1=false → stringRefTag r.1=true → (StringTable.mk old).lookup r.2=(StringTable.mk copied).lookup r.2)
  have before := oldRefs o.v src early.dyn early.pool early.hd early.hp shapes.2.1 early.hr early.strings
  have after := oldRefs o.v b o.dyn o.pool layout.dynamic layout.strings shapes.2.2 rd layout.roles
  let m := o.move b raw
  have left := path_refs copied raw rows 15 m.addr m.file.len (Or.inl rfl) after
  have right := path_refs_to old copied raw early.rows 15 m.addr m.file.len (Or.inl rfl) before
    (fun row mem _ nonPath isRef eq => (kept row mem nonPath isRef).symm.trans eq)
  return ⟨⟨kept,by rw [shapes.1] at right; exact Except.ok.inj (left.symm.trans right)⟩⟩

structure Ready (src raw : ByteArray) (page : Nat) where
  b : ByteArray
  o : Origins
  refs : Array Ref
  original : view src=.ok o.v
  scrub : mipsPathSource o.v src false=.ok b
  early : Outer.Source o.v src raw
  roots : KeptRoots src b raw o early
  retained : changed refs (visibleText raw)=changed early.refs (visibleText raw)
  layout : SourceLayout o b raw refs page
  choice : Chosen o b raw refs page
  roles : FinishRights o b raw refs choice.plan (extractWords choice.plan.operations.writes.toList)

def ready (src raw : ByteArray) (page : Nat) : Except String (Ready src raw page) := do
  let ⟨v,header⟩ ← observe (view src)
  let ⟨b,clean⟩ ← observe (mipsPathSource v src false)
  let o ← elect b
  let ⟨same⟩ ← evidence "source header affected by cleanup" (v=o.v)
  let refs ← o.v.dynamicStrings b
  let ⟨layout⟩ ← qualify o b raw refs page
  let c := choose o b raw refs page layout
  let r ← fromRows o b raw refs layout c.plan c.format (extractWords c.plan.operations.writes.toList)
  let early ← sourceDispatch o.v src raw
  let ⟨kept⟩ ← retainedAfterScrub o src b raw refs layout early
  return ⟨b,o,refs,same ▸ header,same ▸ clean,early,kept.1,kept.2,layout,c,r⟩
end Patchelf.Research.Growth
