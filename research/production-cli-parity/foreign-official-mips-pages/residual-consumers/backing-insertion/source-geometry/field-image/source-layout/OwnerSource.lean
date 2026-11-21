import Issued
open Patchelf Elf ClassView Fields
namespace Patchelf.Research.Growth
def SourceOwners (v : View) (src : ByteArray) (m : Move) :=
  ∀ s∈v.sections, (s.kind=2 ∨ s.kind=11) →
    let schema := v.format.symbol
    s.file.len % schema.size=0 ∧ ∀ i : Fin (s.file.len / schema.size),
      let base := s.file.pos+i*schema.size
      let sym := v.format.field src schema base
      sym .link=m.index → sym .value=m.old.addr ∧ sym .fileSize=0 ∧ sym .info % 16=3 ∧
        Fits schema base src.size .value m.addr

private theorem yielding (n : Nat) (step : Nat → α → Except String (ForInStep α)) (a : α) (I : α → Prop) (ha : I a)
    (each : ∀ i : Fin n, ∀ x, I x → ∃ y, step i x=.ok (.yield y) ∧ I y) :
    ∃ y, (do let x ← forIn [:n] a step; pure (ForInStep.yield x))=Except.ok (.yield y) ∧ I y := by
  obtain ⟨y,ok,yes⟩ := rangeOk n step I each a ha
  exact ⟨y,by rw [ok]; rfl,yes⟩

theorem symbolFields (v : View) (src : ByteArray) (m : Move) (p : PlacementWrites)
    (start : RecordOK src.size p) (roles : SourceOwners v src m) :
    Ok (foldOwners v src p #[m] PlacementWrites.word) (RecordOK src.size) := by
  unfold foldOwners
  apply bindOk (p := RecordOK src.size)
  · rw [←Array.forIn_toList]
    apply listOk _ _ _ _ p start
    intro s member w ok
    have mem : s ∈ v.sections := by simpa using member
    by_cases kind : s.kind=2 ∨ s.kind=11
    · obtain ⟨div,each⟩ := roles s mem kind
      have applies : (s.kind==2 || s.kind==11)=true := by simpa using kind
      simp only [applies,ite_true,div,beq_self_eq_true,need,pure_bind]
      apply yielding _ _ w (RecordOK src.size) ok
      intro i w ok
      let base := s.file.pos+i*v.format.symbol.size
      let sym := v.format.field src v.format.symbol base
      by_cases sameLink : sym .link=m.index
      · obtain ⟨address,zero,kind,fit⟩ := each i sameLink
        obtain ⟨q,written,good⟩ := record_ok _ _ _ _ _ ok fit
        refine ⟨q,?_,good⟩
        dsimp only [sym,base] at sameLink
        simp only [Array.find?_singleton,beq_iff_eq.mpr sameLink.symm,ite_true,address,zero,kind,
          beq_self_eq_true,Bool.and_self,pure_bind,written]
        rfl
      · refine ⟨w,?_,ok⟩
        dsimp only [sym,base] at sameLink
        simp only [Array.find?_singleton,beq_eq_false_iff_ne.mpr (Ne.symm sameLink),Bool.false_eq_true,if_false]
        rfl
    · have no : (s.kind==2 || s.kind==11)=false := by simpa using kind
      exact ⟨w,by simp only [no,Bool.false_eq_true,if_false]; rfl,ok⟩
  · intro w ok; exact ⟨w,rfl,ok⟩
end Patchelf.Research.Growth
#print axioms Patchelf.Research.Growth.symbolFields
