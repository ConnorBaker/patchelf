import DeclaredGeometry
import SourceRoleView
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded I386Image PoolIndex
namespace SingleSource
open DeclaredGeometry

private local instance : DecidableEq ClassView.Section := by
  intro x y
  cases x; cases y
  simp only [ClassView.Section.mk.injEq]
  infer_instance

private theorem fromOK {p : Prop} (r : Except String (PLift p)) (hr : r.isOk=true) : p := by
  cases r with | error => contradiction | ok v => exact v.down

private def projected (q : Project src raw force) (sch : Schema) (base : Nat) (slot : Slot) :=
  (sparseInput src q.p.words).scalar q.s.view.format (sch.locate slot base)

private theorem realField (q : Project src raw force) :
    projected q = q.s.view.format.field (image q.p src) := by
  funext sch base slot
  simp only [projected,sparse_eq,actualInput,image,Format.field]

private def sourceRow (q : Project src raw force) (v : View) (tab : ClassView.Section) (j : Nat) :
    let f := q.s.view.format
    let base := tab.file.pos+j*f.symbol.size
    let old := symAt q.s.view src tab j
    let target := projected q f.symbol base
    Except String (PLift (((target .info % 16 != 1) = true ∧ (old .info % 16 != 1) = true) ∨
      target = old ∧ ordinaryMarkerAbsent old ∧ (active old → old .link < 0xff00 →
        v.sections[old .link]? = q.s.view.sections[old .link]? ∧
        projected q f.sectionTable (v.shBase (old .link)) .flags =
        f.field src f.sectionTable (q.s.view.shBase (old .link)) .flags))) := do
  let f := q.s.view.format
  let base := tab.file.pos+j*f.symbol.size
  let old := symAt q.s.view src tab j
  if no : (old .info % 16 != 1) = true then
    let ⟨info⟩ ← demand ((projected q f.symbol base .info % 16 != 1) = true) "symbol became an object"
    return ⟨.inl ⟨info,no⟩⟩
  let ⟨absent⟩ ← demand (ordinaryMarkerAbsent old) "structured object needs DYNAMIC extent coverage"
  let ⟨owner⟩ ← demand (active old → old .link < 0xff00 →
      v.sections[old .link]? = q.s.view.sections[old .link]? ∧
      projected q f.sectionTable (v.shBase (old .link)) .flags =
      f.field src f.sectionTable (q.s.view.shBase (old .link)) .flags) "changed object owner"
  let a := Span.mk base f.symbol.size
  let ⟨backed⟩ ← demand (a.pos+a.len ≤ src.size) "unbacked symbol record"
  let ⟨bytes⟩ ← q.held a
  return ⟨.inr ⟨by
    rw [realField]
    funext k
    have ⟨lo,hi⟩ := f.symbol.locate_bounds base k
    exact a.read_congr bytes backed (emit_size ..) f _ _ lo hi,absent,owner⟩⟩

private def enrolledTable (q : Project src raw force) (v : View) (i : Nat) (tab : ClassView.Section) :
    let f := q.s.view.format
    Except String (PLift (v.sections[i]? = some tab ∧
      projected q f.sectionTable (v.shBase i) .entrySize =
      f.field src f.sectionTable (q.s.view.shBase i) .entrySize ∧
      ∀ j : Fin (tab.file.len/f.symbol.size), (sourceRow q v tab j).isOk=true)) :=
  demand _ "symbol table geometry, roster field or structured marker"

def Project.declaredRoster (q : Project src raw force) :
    let m := q.p.model src q.s.view.format
    Except String (PLift (∀ t : PathNameSource, t.view = m.v →
      pathObjects (image q.p src) t = pathObjects src q.s ∧
      structuredObjects (image q.p src) t = structuredObjects src q.s)) := do
  let m := q.p.model src q.s.view.format
  let v := m.v
  let old := q.s.view.sections
  let ⟨count⟩ ← demand (v.sections.size = old.size) "section count changed"
  let ⟨allTabs⟩ ← demand (∀ i : Fin old.size, ((v.sections[i.val]?).getD old[i]).kind = old[i].kind ∧
      (isTable old[i] → (enrolledTable q v i old[i]).isOk=true)) "declared symbol table selection"
  have fr : Frame src (image q.p src) q.s.view v := by
    refine ⟨emit_size ..,rfl,count,?_,?_⟩
    · intro tab i mem
      have h := Array.mem_zipIdx' mem
      exact h.2 ▸ (allTabs ⟨i,h.1⟩).1
    · intro tab i mem kind
      have h := Array.mem_zipIdx' mem
      have ht : (enrolledTable q v i tab).isOk=true := by
        rw [h.2] at kind ⊢
        exact (allTabs ⟨i,h.1⟩).2 kind
      obtain ⟨atNew,entry,points⟩ := fromOK _ ht
      refine ⟨atNew,?_,?_⟩
      · rw [realField] at entry; exact entry
      · intro j hj
        have row := fromOK _ (points ⟨j,hj⟩)
        simp only [realField] at row
        exact row
  return ⟨fun t hv => roster q.s t (hv.symm ▸ fr)⟩

def Project.declaredRosters (q : Project src raw force) : Except String (PLift (
    ∀ t : PathNameSource, pathNameSource (image q.p src) = .ok (some t) →
      pathObjects (image q.p src) t = pathObjects src q.s ∧
      structuredObjects (image q.p src) t = structuredObjects src q.s)) := do
  let ⟨cert⟩ ← q.declaredRoster
  have parsed : view (image q.p src) = .ok (q.p.model src q.s.view.format).v := by
    simpa only [model_out] using (q.p.model src q.s.view.format).parsed q.frame
  return ⟨fun t h => cert t (Except.ok.inj ((electedView h).symm.trans parsed))⟩

def fromOriginalDeclared (src raw : ByteArray) (force : Bool) :
    Except String {q : Project src raw force // ObjectAgreement q ∧
      ∀ t : PathNameSource, pathNameSource (image q.p src) = .ok (some t) →
        pathObjects (image q.p src) t = pathObjects src q.s ∧
        structuredObjects (image q.p src) t = structuredObjects src q.s} := do
  let ⟨q,o⟩ ← fromOriginalObjects src raw force
  return ⟨q,o,(← q.declaredRosters).down⟩

end SingleSource
