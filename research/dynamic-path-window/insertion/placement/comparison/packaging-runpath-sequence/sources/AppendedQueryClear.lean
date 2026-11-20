import AppendedQueryPlan
namespace ElfDenotation.RelocationNames
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore RuntimeSymbolBindings TypedRelocations
open NameOnly.RuntimeCore RuntimeTrailingRemoval
set_option linter.concreteInstances false

theorem option_clear_data
    {a : Option (RuntimeRoles.Range src order programs role)}
    {b : Option (RuntimeRoles.Range dst nextOrder nextPrograms role)}
    (ps : nextPrograms=programs) (same : EagerVersym.roleData b=EagerVersym.roleData a) :
    b.toList.all (fun r => rangeClear r writes) = a.toList.all (fun r => rangeClear r writes) := by
  subst nextPrograms
  cases a with
  | none => cases b <;> simp_all [EagerVersym.roleData]
  | some a =>
    cases b with
    | none => simp [EagerVersym.roleData] at same
    | some b =>
      have eq := Option.some.inj same
      have ha := congrArg Prod.fst eq
      have hs := congrArg (fun p => p.2.1) eq
      dsimp only at ha hs
      have mapping := b.extent.mapping
      rw [ha,hs] at mapping
      have off := Except.ok.inj (mapping.symm.trans a.extent.mapping)
      simp only [Option.toList_some,List.all_cons,List.all_nil,Bool.and_true]
      simp only [rangeClear,off,hs]

theorem plan_clear_data [QueryPolicy] (p : Plan src) (q : Plan dst)
    (input : q.input=append p.input idx) (sym : q.sym=p.sym)
    (main : q.main=p.main) (plt : q.plt=p.plt)
    (gm : EagerVersym.roleData q.roles.main=EagerVersym.roleData p.roles.main)
    (gt : EagerVersym.roleData q.roles.plt=EagerVersym.roleData p.roles.plt) :
    clear q writes=clear p writes := by
  have ps : q.roles.programs=p.roles.programs := by
    rw [(view_input_fields q.roles q.inputRead).2.2.1,input]
    exact (view_input_fields p.roles p.inputRead).2.2.1.symm
  unfold clear
  rw [option_clear_data ps gm,option_clear_data ps gt,sym,main,plt]

private theorem apart_smaller {a n x l y k : Nat} (apart : Apart a n x l)
    (start : x ≤ y) (finish : y+k ≤ x+l) : Apart a n y k := by
  rcases apart with h|h <;> unfold Apart <;> omega

/-- Clearance is downward closed under source-numeric write support inclusion. -/
theorem clear_subwrites [QueryPolicy] (p : Plan src) (checked : clear p old = true)
    (smaller : ∀ w ∈ next, ∃ v ∈ old, v.1 ≤ w.1 ∧ w.1+w.2 ≤ v.1+v.2) :
    clear p next=true := by
  have rangeSmall {o : ByteOrder} {ps : List RuntimeRoles.Program} {role : RuntimeRoles.Role}
      {r : RuntimeRoles.Range src o ps role} (hit : rangeClear r old=true) :
      rangeClear r next=true := by
    apply List.all_eq_true.mpr
    intro w hw
    obtain ⟨v,hv,lo,hi⟩ := smaller w hw
    exact decide_eq_true (apart_smaller (of_decide_eq_true (List.all_eq_true.mp hit v hv)) lo hi)
  have checks := Bool.and_eq_true_iff.mp checked
  have ranges := Bool.and_eq_true_iff.mp checks.1
  apply Bool.and_eq_true_iff.mpr
  refine ⟨Bool.and_eq_true_iff.mpr ⟨?_,?_⟩,?_⟩
  · exact List.all_eq_true.mpr fun r hr => rangeSmall (List.all_eq_true.mp ranges.1 r hr)
  · exact List.all_eq_true.mpr fun r hr => rangeSmall (List.all_eq_true.mp ranges.2 r hr)
  · apply List.all_eq_true.mpr
    intro w hw
    obtain ⟨v,hv,lo,hi⟩ := smaller w hw
    apply List.all_eq_true.mpr
    intro d hd
    have old := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp checks.2 v hv) d hd)
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (apart_smaller (of_decide_eq_true old.1) lo hi),
      decide_eq_true (apart_smaller (of_decide_eq_true old.2) lo hi)⟩
end ElfDenotation.RelocationNames
