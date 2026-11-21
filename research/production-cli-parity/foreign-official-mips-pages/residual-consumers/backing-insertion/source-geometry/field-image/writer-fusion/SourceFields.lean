import RoomFusion
import FieldsProjection
import SelectedWrites
open Patchelf Elf ClassView Fields
open Patchelf.Research.Growth
namespace Patchelf.Research.FieldFusion
private theorem yielding (n : Nat) (step : Nat → α → Except String (ForInStep α)) (a : α) (I : α → Prop) (ha : I a)
    (each : ∀ i : Fin n, ∀ x, I x → ∃ y, step i x=.ok (.yield y) ∧ I y) :
    ∃ y, (do let x ← forIn [:n] a step; pure (ForInStep.yield x))=Except.ok (.yield y) ∧ I y := by
  obtain ⟨y,ok,yes⟩ := rangeOk n step I each a ha
  exact ⟨y,by rw [ok]; rfl,yes⟩

theorem owners_replay (v : View) (src : ByteArray) (m : Move) (start : ByteArray) (p : PlacementWrites × ByteArray)
    (initial : Replays v.format src start p) (roles : SourceOwners v src m) :
    Ok (foldOwners v src p #[m] (pairedWord v.format)) (Replays v.format src start) := by
  unfold foldOwners
  apply bindOk (p := Replays v.format src start)
  · rw [←Array.forIn_toList]
    apply listOk _ _ _ _ p initial
    intro s member w ok
    have mem : s ∈ v.sections := by simpa using member
    by_cases kind : s.kind=2 ∨ s.kind=11
    · obtain ⟨div,each⟩ := roles s mem kind
      have applies : (s.kind==2 || s.kind==11)=true := by simpa using kind
      simp only [applies,ite_true,div,beq_self_eq_true,need,pure_bind]
      apply yielding _ _ w (Replays v.format src start) ok
      intro i w ok
      let base := s.file.pos+i*v.format.symbol.size
      let sym := v.format.field src v.format.symbol base
      by_cases sameLink : sym .link=m.index
      · obtain ⟨address,zero,kind,fit⟩ := each i sameLink
        obtain ⟨q,written,good⟩ := paired_word v.format src start _ _ _ _ _ ok fit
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
theorem moved_replay (v : View) (src : ByteArray) (m : Move) (load newSize : Nat)
    (rights : MoveRights v src m load newSize) (start : ByteArray) (p : PlacementWrites × ByteArray) (ok : Replays v.format src start p) :
    Ok (movedFields v src p #[m] m.index none load newSize (pairedWord v.format)) (Replays v.format src start) := by
  unfold movedFields
  apply bindOk (p := Replays v.format src start)
  · rw [←Array.forIn_toList]
    apply listOk _ _ _ _ p ok
    intro t mem w hw
    have same : t=m := by simpa using mem
    subst t
    simp only [bne_self_eq_false,Bool.false_eq_true,if_false]
    let assign := fun (c : Slot × Nat) (acc : PlacementWrites × ByteArray) => do
      return ForInStep.yield (← pairedWord v.format acc v.format.sectionTable (v.shBase m.index) c.1 c.2)
    have entries : Ok (forIn [(Slot.offset,m.file.pos),(.address,m.addr),(.fileSize,m.file.len)] w assign) (Replays v.format src start) := by
      apply listOk _ _ _ _ w hw
      intro c member b good
      obtain ⟨q,written,bound⟩ := paired_word v.format src start _ _ _ _ _ good (rights.1 c member)
      exact ⟨q,by simp only [assign,written]; rfl,bound⟩
    obtain ⟨q,issued,hq⟩ := entries
    exact ⟨q,by change (forIn _ w assign >>= fun x => pure (ForInStep.yield x))=_; rw [issued]; rfl,hq⟩
  intro w ok
  apply bindOk (p := Replays v.format src start)
  · apply listOk _ _ _ _ w ok
    intro k member b hb
    obtain ⟨q,written,bound⟩ := paired_word v.format src start _ _ _ _ _ hb (rights.2 k member)
    exact ⟨q,by simp only [pure_bind,written]; rfl,bound⟩
  intro b hb; exact ⟨b,rfl,hb⟩
theorem dynamic_replay (v : View) (src : ByteArray) (m : Move) (start : ByteArray) (p : PlacementWrites × ByteArray)
    (ok : Replays v.format src start p) (owners : SourceOwners v src m)
    (r : RowRights v.format src.size tab sz path addr bytes tag index) :
    Ok (dynamicFields v src p #[m] tab sz path addr bytes tag index (pairedWord v.format)) (Replays v.format src start) := by
  unfold dynamicFields
  obtain ⟨a,ha,qa⟩ := paired_word v.format src start _ _ _ _ _ ok r.1
  obtain ⟨b,hb,qb⟩ := paired_word v.format src start _ _ _ _ _ qa r.2.1
  obtain ⟨c,hc,qc⟩ := paired_word v.format src start _ _ _ _ _ qb r.2.2.1
  obtain ⟨d,hd,qd⟩ := paired_word v.format src start _ _ _ _ _ qc r.2.2.2
  simp only [ha,hb,hc,hd,bind,Except.bind,pure,Except.pure]
  obtain ⟨z,done_,good⟩ := owners_replay v src m start d qd owners
  exact ⟨z,by rw [done_],good⟩

#print axioms dynamic_replay
end Patchelf.Research.FieldFusion
