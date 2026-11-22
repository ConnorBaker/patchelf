import Image
import Owners
open Patchelf Elf ClassView MappedPathSet StoredNeeded I386Image PoolSource
namespace OriginalField.Symbols
abbrev Field := Schema → Nat → Slot → Nat
private def active (t : ClassView.Section) := !(t.kind != 2 && t.kind != 11)
private def owner (v : View) (f : Field) (n value : Nat) : Option (Nat × Bool × Nat) :=
  v.sections[n]?.map fun s => (s.addr,decide (value<s.addr+s.file.len),f v.format.sectionTable (v.shBase n) .flags &&& 2)

private def facts (v : View) (f : Field) (t : ClassView.Section) (i : Nat) :=
  let sym := f v.format.symbol (t.file.pos+i*v.format.symbol.size)
  (sym .link,sym .info % 16,sym .value,owner v f (sym .link) (sym .value))

private def support (v w : View) (f g : Field) (t u : ClassView.Section) : Prop :=
  active t=active u ∧ (active t=true → t.file.len=u.file.len ∧
    ∀ i : Fin (t.file.len/v.format.symbol.size), facts v f t i=facts w g u i)

private instance (v w : View) (f g : Field) (t u : ClassView.Section) : Decidable (support v w f g t u) := by
  unfold support
  letI (i : Fin (t.file.len/v.format.symbol.size)) : Decidable (facts v f t i=facts w g u i) := inferInstanceAs (Decidable ((_ : Nat × Nat × Nat × Option (Nat × Bool × Nat))=_))
  infer_instance

private theorem zipped (xs : Array α) : xs.zipIdx =
    (Array.finRange xs.size).map fun i => (xs[i],i.val) := by
  apply Array.ext (by simp)
  intro k h j
  rw [Array.getElem_zipIdx,Array.getElem_map]
  simp
private theorem parallel [Monad m] [LawfulMonad m] (xs ys : Array α) (len : xs.size=ys.size)
    (a : α × Nat → β → m (ForInStep β)) (b : α × Nat → β → m (ForInStep β)) (init : β)
    (step : ∀ i : Fin xs.size, ∀ acc, a (xs[i],i) acc=b (ys[i.val]'(len ▸ i.isLt),i) acc) :
    forIn xs.zipIdx init a=forIn ys.zipIdx init b := by
  have right : ys.zipIdx = (Array.finRange xs.size).map fun i => (ys[i.val]'(len ▸ i.isLt),i.val) := by
    apply Array.ext (by simp [len])
    intro k h j
    rw [Array.getElem_zipIdx,Array.getElem_map]
    simp
  rw [zipped xs,right,Array.forIn_map,Array.forIn_map]
  exact congrArg (forIn (Array.finRange xs.size) init) (funext fun i => funext (step i))

private theorem rangeSteps (n : Nat) (a b : Nat → β → Except String (ForInStep β)) (init : β)
    (step : ∀ i<n, ∀ acc,a i acc=b i acc) : forIn [:n] init a=forIn [:n] init b := by
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  apply List.forIn'_congr rfl rfl
  intro i mem acc
  apply step
  simpa using mem

private theorem observer (v w : View) (f g : Field) (fmt : v.format=w.format)
    (len : v.sections.size=w.sections.size) (inputs : ∀ i : Fin v.sections.size,
      support v w f g (v.sections[i]) (w.sections[i.val]'(len ▸ i.isLt))) :
    StageOwners.ownersAt v f=StageOwners.ownersAt w g := by
  simp only [StageOwners.ownersAt,pure_bind,bind_pure]
  apply parallel _ _ len
  intro k acc
  obtain ⟨on, factsEq⟩ := inputs k
  by_cases h : active v.sections[k]=true
  · have h' := on ▸ h
    obtain ⟨length,each⟩ := factsEq h
    simp only [active,Bool.not_eq_true'] at h h'
    simp only [h,h',Bool.false_eq_true,↓reduceIte,←fmt,←length]
    congr 1
    funext _
    congr 1
    apply rangeSteps
    intro i hi out
    have parts := each ⟨i,hi⟩
    simp only [facts,Prod.mk.injEq] at parts
    obtain ⟨link,kind,value,domain⟩ := parts
    simp only [←fmt] at link kind value domain
    rw [link,kind,value]
    unfold owner at domain
    simp only [←fmt,link,value] at domain
    split <;> rename_i test
    · rfl
    · generalize g v.format.symbol ((w.sections[k.val]'(len ▸ k.isLt)).file.pos+i*v.format.symbol.size) .link=q at domain ⊢
      cases hv : v.sections[q]? <;> cases hw : w.sections[q]? <;>
        simp only [hv, hw, Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq, Prod.mk.injEq] at domain ⊢
      · have extent := domain.2.1
        rw [domain.1] at extent
        simp only [SectionDisplacement.offset,SectionDisplacement.inOwner,domain.1,extent,domain.2.2]
        rfl
  · have hv : active v.sections[k]=false := Bool.eq_false_iff.mpr h
    have hw := on ▸ hv
    simp only [active,Bool.not_eq_false'] at hv hw
    simp only [hv,hw,if_true]

def retained (r : Moved.Image src) : E (PLift
    (∃ old, ownedSectionSymbols src=.ok old ∧ ownedSectionSymbols r.clean=.ok old)) := do
  let m := r.model r.before.view.format
  let ⟨g⟩ ← m.enroll
  let ⟨v,oldView⟩ ← getRead (view src)
  let ⟨old,obs⟩ ← getRead (ownedSectionSymbols src)
  let ⟨same⟩ ← demand (v.format=m.v.format ∧ v.sections.size=m.v.sections.size) "changed table directory"
  let a := v.format.field src
  let b := r.file.field m.v.format
  let ⟨inputs⟩ ← demand (∀ i : Fin v.sections.size,
    support v m.v a b (v.sections[i]) (m.v.sections[i.val]'(same.2 ▸ i.isLt))) "changed symbol or owner field"
  have common := observer v m.v a b same.1 same.2 inputs
  return ⟨old,obs,by
    have parsed : view r.clean=.ok m.v := r.modelOut _ ▸ m.parsed g
    rw [StageOwners.originalOwners,oldView] at obs
    dsimp only [b] at common
    rw [r.fileActual] at common
    rw [StageOwners.originalOwners,parsed]
    exact common.symm.trans obs⟩
end OriginalField.Symbols
