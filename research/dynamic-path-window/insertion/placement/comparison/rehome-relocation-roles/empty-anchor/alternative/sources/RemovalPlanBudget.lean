import RemovalQueryBudget
import LeadingWriteBudget
namespace ElfDenotation.RelocationNames
open Growth LocalRoles RoleCore TypedRelocations RuntimeTrailingRemoval
set_option linter.concreteInstances false
variable [QueryPolicy]

theorem charges {r : Option (RuntimeRoles.Range src order programs role)}
    (ok : groupBudget programs base lo len (roleGeometry r) = true) :
    (∀ x, r = some x → x.extent.size=0 ∨ Apart x.extent.offset x.extent.size lo len) ∧
    ∀ n ∈ ordinals (optionRows r), mappedApart programs (base+n*24) 24 lo len = true := by
  cases r with
  | none => simp [optionRows,ordinals]
  | some x =>
    have both := Bool.and_eq_true_iff.mp ok
    refine ⟨?_,by simpa [optionRows] using List.all_eq_true.mp both.2⟩
    intro y eq
    cases eq
    simpa only [mappedApart,show NameOnly.RuntimeCore.segments programs = RuntimeRoles.segments programs from rfl,
      x.extent.mapping,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq] using both.1

theorem budget_clear (p : Plan src)
    (main : groupBudget p.roles.programs p.sym.address lo len (roleGeometry p.roles.main) = true)
    (plt : groupBudget p.roles.programs p.sym.address lo len (roleGeometry p.roles.plt) = true)
    (pool : Apart p.sym.offset p.sym.size lo len)
    (inside : ∀ w ∈ writes, lo ≤ w.1 ∧ w.1+w.2 ≤ lo+len) : clear p writes = true := by
  obtain ⟨a,m⟩ := charges main
  obtain ⟨b,n⟩ := charges plt
  obtain ⟨hd,hp,_⟩ := input_stages p.inputRead
  have ps : p.input.programs = p.roles.programs := by
    have eq := Prod.mk.inj (Except.ok.inj (hd.symm.trans p.roles.headerObserved))
    rw [eq.1,eq.2] at hp
    exact Except.ok.inj (hp.symm.trans p.roles.programsObserved)
  have first := group_demands p.mainRead (fun i hi => (congrArg (fun prog => mappedApart prog (p.sym.address+i*24) 24 lo len) ps).trans (m i hi)) pool
  have second := group_demands p.pltRead (fun i hi => (congrArg (fun prog => mappedApart prog (p.sym.address+i*24) 24 lo len) ps).trans (n i hi)) pool
  unfold clear
  simp only [Bool.and_eq_true_iff]
  refine ⟨⟨?_,?_⟩,?_⟩
  · apply List.all_eq_true.mpr
    intro r hr
    apply List.all_eq_true.mpr
    intro w hw
    exact decide_eq_true ((a r (by simpa using hr)).imp_right (fun hit => sub_apart hit (inside w hw).1 (inside w hw).2))
  · apply List.all_eq_true.mpr
    intro r hr
    apply List.all_eq_true.mpr
    intro w hw
    exact decide_eq_true ((b r (by simpa using hr)).imp_right (fun hit => sub_apart hit (inside w hw).1 (inside w hw).2))
  · apply List.all_eq_true.mpr
    intro w hw
    apply List.all_eq_true.mpr
    intro d hd
    have ranges := (List.mem_append.mp hd).elim (first d) (second d)
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (sub_apart ranges.1 (inside w hw).1 (inside w hw).2),
      decide_eq_true (sub_apart ranges.2 (inside w hw).1 (inside w hw).2)⟩

end ElfDenotation.RelocationNames
