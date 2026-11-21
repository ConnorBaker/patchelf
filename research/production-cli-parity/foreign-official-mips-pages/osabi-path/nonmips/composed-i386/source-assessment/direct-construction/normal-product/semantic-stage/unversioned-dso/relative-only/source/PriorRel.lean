import Patchelf.Elf.SourceInsertion.PairedRetention
open Patchelf Elf ClassView DirectRelocations I386Relocations
namespace I386Image
private def before (p : Model) (g : p.Frame) (w : Geometry p) (rows : Rows)
    (active : p.v.activeRuntimeRows p.out w.ext.pos w.ext.len (some w.pages)=.ok rows) :
    Except String (PLift (retainRuntimeRelocations p.src p.out=.ok ())) := do
  let rel ← required rows 17
  let plt ← required rows 23
  let nr ← required rows 18
  let np ← required rows 2
  let ⟨a,ha⟩ ← p.mappedBytes g w rel nr
  let ⟨b,hb⟩ ← p.mappedBytes g w plt np
  let pair : Pair := ⟨rel,plt,a,b⟩
  let ⟨coords⟩ ← select pair rows
  let ⟨facts⟩ ← demand (a.size=nr ∧ b.size=np ∧ w.ext.len≠0 ∧ p.format.word=4 ∧
      a.size≠0 ∧ a.size%8=0 ∧ b.size≠0 ∧ b.size%8=0 ∧
      relativeOffsets p.format 17 a=#[] ∧ relativeOffsets p.format 17 b=#[])
      "requires two nonempty complete i386 REL tables without implicit relative sites"
  have target := paired_tables p.v p.out w.pages w.origin w.ext rows pair nr np
    w.parsed w.mapped w.selected w.declared active coords ha hb facts
  let ⟨(sf,old),read⟩ ← getRead (relocationViews p.src View.i386ProgramRoles sample)
  let newRoles := [pair.sampled,pair.sampled]
  let ⟨same⟩ ← demand ((sf==p.format && old.map (·.map Prod.fst)==newRoles.map (·.map Prod.fst))=true ∧
    ((old.zip newRoles).all fun (xs,ys) => (xs.zip ys).all fun (s,t) => !s.2 || t.2)=true)
    "source-projected record or alignment conflicts with original reader"
  return ⟨paired_fromReads p.src p.out sf p.format old newRoles read target same⟩


theorem previous_pair (p : Model) (g : p.Frame) (w : Geometry p) (rows : Rows)
    (active : p.v.activeRuntimeRows p.out w.ext.pos w.ext.len (some w.pages)=.ok rows)
    (present : coord rows 23 = .ok (some plt)) :
    p.relocations g w rows active = before p g w rows active := by
  have ok_bind {α β : Type} (val : α) (k : α → Except String β) : (Except.ok val >>= k)=k val := rfl
  simp [ok_bind,Model.relocations,Model.pairedReadings,before,present,bind_assoc,pure_bind,bind_pure_comp]
theorem every_previous_success (p : Model) (g : p.Frame) (w : Geometry p) (rows : Rows)
    (active : p.v.activeRuntimeRows p.out w.ext.pos w.ext.len (some w.pages)=.ok rows)
    {witness : PLift (retainRuntimeRelocations p.src p.out=.ok ())}
    (success : before p g w rows active=.ok witness) :
    p.relocations g w rows active=.ok witness := by
  cases rel : required rows 17 with
  | error e => simp [before,rel,bind,Except.bind] at success
  | ok addr =>
    cases plt : coord rows 23 with
    | error e =>
      have no : required rows 23=.error e := by simp [required,plt,bind,Except.bind]
      simp [before,rel,no,bind,Except.bind] at success
    | ok value =>
      cases value with
      | none =>
        have no : required rows 23=.error "missing runtime relocation coordinate" := by
          simp only [required,plt,bind,Except.bind]; rfl
        simp [before,rel,no,bind,Except.bind] at success
      | some addr => exact (previous_pair _ _ _ _ _ plt).trans success
#print axioms every_previous_success
end I386Image
