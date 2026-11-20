import EagerPlacedQueries
import OptionalRoleBytes
import PackageSequence
namespace ElfDenotation.EagerPlaced
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore TypedRelocations
open TypedGapInsertion UsefulConstruction GapInsertion SharedDocument NamedSectionTable DirectBoundary
open RelocationNames RuntimeSymbolBindings PackageVersions
local instance : QueryPolicy := aarch64Names
variable {watchPolicy : InsertionContext.WatchPolicy}

def policy (p : SequencePlacementFor watchPolicy src text) := admitted (sourcePlacement_iff.mp p.placement)

theorem sequence_reads (p : SequencePlacementFor watchPolicy src text) (ready : policy p = true) (result : SequenceFor watchPolicy src text) :
    (∃ val, EagerVersym.observe src = .ok val ∧ EagerVersym.observe result.middle = .ok val ∧
      EagerVersym.observe result.output = .ok val) ∧
      RoleGeometry.InputOrders src result.middle result.output := by
  rcases result with ⟨mid,final,produced,removed,eff,_,mr,er⟩
  dsimp only
  obtain ⟨out,run,rep⟩ := produced
  let c := sourcePlacement_iff.mp p.placement
  have admiss : admitted c = true := ready
  cases hg : geometry src with
  | error e => simp [admitted,hg] at admiss
  | ok g =>
    have ok : permitted c (scheduleOf (ofBoundary p.before) g) = true := by simpa only [admitted,hg] using admiss
    obtain ⟨w,built,b,me,om,_,pm,_,_,tags,bounds⟩ := placed_metadata p.placement p.useful p.geometry run
    obtain ⟨other,found,⟨plan⟩⟩ := ThreePolicyRemoval.rehome_plan p.placement p.useful p.geometry p.symbols
    cases Except.ok.inj (run.symm.trans found)
    obtain ⟨d,rm,output⟩ := removed
    obtain ⟨_,_,_,present⟩ := eff
    have qp : CommonRemoval.Plan mid := rep.symm ▸ plan
    obtain ⟨q,target⟩ := removal_target rm qp present
    have em := rep.trans me
    have ef := output.trans target
    clear rep me output target
    subst mid
    subst final
    have middle := boundary_input b
    obtain ⟨endRead,fr⟩ := CommonRemoval.actual_frame q middle
    have geomM := mr.1.trans hg
    have geomF := er.1.trans hg
    let old := ofBoundary p.before
    let fresh := ofBoundary b
    have mq : scheduleOf fresh g = scheduleOf old g := by
      apply scheduled
      intro n mem
      apply tags
      · simp at mem; omega
      · simp at mem; omega
    have fq : scheduleOf (CommonRemoval.updated fresh) g = scheduleOf fresh g := by
      apply scheduled
      intro n mem
      apply updated_selector <;> simp at mem <;> omega
    obtain ⟨v,a,h,e⟩ := query_reads c built (scheduleOf old g) ok fr (bounds q)
      fresh (CommonRemoval.updated fresh) om om pm pm
    refine ⟨⟨v,(observe_data (boundary_input p.before) hg).trans a,
      (observe_data middle geomM).trans (by change runQueries _ fresh (scheduleOf fresh g)=_;rw [mq];exact h),
      (observe_data endRead geomF).trans (by change runQueries _ (CommonRemoval.updated fresh) (scheduleOf (CommonRemoval.updated fresh) g)=_;rw [fq,mq];exact e)⟩,?_⟩
    exact ⟨ofBoundary p.before,ofBoundary b,CommonRemoval.updated (ofBoundary b),
      boundary_input p.before,middle,endRead,om,om⟩

theorem sequence_eager (p : SequencePlacementFor watchPolicy src text)
    (ready : policy p = true) (result : SequenceFor watchPolicy src text) :
    ∃ val, EagerVersym.observe src = .ok val ∧ EagerVersym.observe result.middle = .ok val ∧
      EagerVersym.observe result.output = .ok val :=
  (sequence_reads p ready result).1

theorem public_reads (ran : runPackageSequenceFor watchPolicy src text policy = .ok result) :
    (∃ val, EagerVersym.observe src = .ok val ∧ EagerVersym.observe result.middle = .ok val ∧
      EagerVersym.observe result.output = .ok val) ∧
      RoleGeometry.InputOrders src result.middle result.output := by
  obtain ⟨a,_,_⟩ := package_sequence_sound ran
  exact sequence_reads a.placement a.permitted result
theorem public_eager (ran : runPackageSequenceFor watchPolicy src text policy = .ok result) :
    ∃ val, EagerVersym.observe src = .ok val ∧ EagerVersym.observe result.middle = .ok val ∧
      EagerVersym.observe result.output = .ok val :=
  (public_reads ran).1
end ElfDenotation.EagerPlaced
