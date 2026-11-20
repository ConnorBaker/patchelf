import NormalRunpathSequence
namespace ElfDenotation.RelocationNames
open Growth LocalRoles RoleCore RuntimeSymbolBindings SymbolRunpathChoice
set_option linter.concreteInstances false
variable [QueryPolicy]

omit [QueryPolicy] in
theorem removed_frame (result : SymbolRunpathChoice.Result src text) {d : StableRemoval.Result result.target}
    (removed : StableRemoval.remove result.target = .ok d)
    (physical : CommonRemoval.Plan result.target)
    (selected : CommonRemoval.qualify result.target = .ok physical)
    (read : readInput result.target = .ok input) :
    Framed result.target d.target physical.writes ∧
      readInput d.target = .ok (CommonRemoval.updated input) := by
  obtain ⟨others,names,_,present⟩ := result.effect
  have low : CommonRemoval.remove result.target = .ok (CommonRemoval.realize physical) := by
    simp only [CommonRemoval.remove,selected,Functor.map,Except.map]
  have stable := StableRemoval.changed low present
  cases Except.ok.inj (stable.symm.trans removed)
  exact (CommonRemoval.actual_frame physical read).symm

/-- The actual two normal calls expose one elected source plan and both byte
frames. The second support is contained in the original insertion slot. -/
theorem setWith_removal_frames {result : SymbolRunpathChoice.Result src text}
    {d : StableRemoval.Result result.target} (hit : setWith src text extra = .ok result)
    (removed : StableRemoval.remove result.target = .ok d) :
    ∃ (p : Plan src) (idx : Fin (256^8)) (writes : List (Nat × Nat)),
      extra p writes = true ∧ clear p writes = true ∧
      Framed src result.target writes ∧
      readInput result.target = .ok (append p.input idx) ∧
      Framed result.target d.target [(slot p.input,8)] ∧
      readInput d.target = .ok (CommonRemoval.updated (append p.input idx)) ∧
      (slot p.input,16) ∈ writes := by
  obtain ⟨p,c,hs|hf⟩ := selected_branch hit
  all_goals have eqInput := Except.ok.inj (c.inputRead.symm.trans p.inputRead)
  · obtain ⟨idx,fr,read⟩ := stored_framed c hs.1
    obtain ⟨physical,selected,span⟩ := AppendedRemoval.stored_result_details c hs.1
    obtain ⟨frame,actual⟩ := removed_frame result removed physical selected read
    rw [span,eqInput] at frame
    rw [eqInput] at read actual fr
    exact ⟨p,idx,storedRanges p,hs.2.1,hs.2.2,fr,read,frame,actual,by simp [storedRanges,storedWrites]⟩
  · obtain ⟨idx,pool,old,fr,read⟩ := fresh_framed c hf.1
    obtain ⟨physical,selected,span⟩ := AppendedRemoval.fresh_result_details c hf.1
    obtain ⟨frame,actual⟩ := removed_frame result removed physical selected read
    rw [span,eqInput] at frame
    rw [eqInput] at old read actual fr
    have coords := symbols_pool p.input pool p.symbolsRead old
    have ranges : freshRanges p text = freshWrites p.input pool text := by
      simp only [freshRanges,freshWrites,SingleSourceNewText.textPosition,SingleSourceNewText.poolIndex,
        coords.1,coords.2]
    rw [←ranges] at fr
    exact ⟨p,idx,freshRanges p text,hf.2.1,hf.2.2,fr,read,frame,actual,by simp [freshRanges,freshWrites,storedWrites]⟩
end ElfDenotation.RelocationNames
namespace ElfDenotation.NormalRunpath
open Growth LocalRoles RoleCore RelocationNames
local instance : QueryPolicy := aarch64Names

theorem pool_trace (hit : pool src text extra = .ok result) :
    ∃ r d, setWith src text extra = .ok r ∧ StableRemoval.remove r.target = .ok d ∧
      result.middle = r.target ∧ result.output = d.target := by
  unfold pool at hit
  cases first : MonadAttach.attach (setWith src text extra) with
  | error _ => simp only [first,Bind.bind,Except.bind] at hit; contradiction
  | ok r =>
    simp only [first,Bind.bind,Except.bind] at hit
    cases second : MonadAttach.attach (StableRemoval.remove r.val.target) with
    | error _ => simp only [second] at hit; contradiction
    | ok d =>
      simp only [second,Pure.pure,Except.pure] at hit
      cases Except.ok.inj hit
      exact ⟨r.val,d.val,r.property,d.property,rfl,rfl⟩
end ElfDenotation.NormalRunpath
