import RelocationObservationFrame
namespace ElfDenotation.RelocationNames
-- The observation policy is intentionally an implicit module-wide parameter.
set_option linter.concreteInstances false
variable [QueryPolicy]
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore RuntimeSymbolBindings
open NameOnly.RuntimeCore TypedRelocations

omit [QueryPolicy] in
theorem symbols_fit (hit : symbols src input = .ok sym) : sym.offset+sym.size ≤ src.size := by
  unfold symbols at hit
  cases hc : coordinates input with
  | error err => simp [hc,Bind.bind,Except.bind] at hit
  | ok coords =>
    obtain ⟨address,pool,size⟩ := coords
    cases hm : mapExtent src input.programs pool size with
    | error err => simp [hc,hm,Bind.bind,Except.bind] at hit
    | ok e =>
      simp only [hc,hm,Bind.bind,Except.bind,Pure.pure,Except.pure] at hit
      cases hit
      rw [←(mapExtent_fields hm).2]
      exact e.fits

theorem plan_frame (p : Plan src) (idx : Fin (256^8))
    (targetInput : readInput dst = .ok (append p.input idx))
    (checked : clear p writes = true)
    (frame : SymbolRunpathChoice.Framed src dst writes) :
    observe src = .ok (names p.main,names p.plt) ∧
    observe dst = .ok (names p.main,names p.plt) := by
  rcases p with ⟨v,input,sym,ms,ps,profile,hi,sy,hm,hp⟩
  rcases v with ⟨o,h,programs,entries,main,plt,vh,vp,vd,vr⟩
  dsimp only at *
  obtain ⟨ih,ip,id⟩ := input_stages hi
  have eq := Except.ok.inj (vh.symm.trans ih)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  have eq := Except.ok.inj (vp.symm.trans ip)
  cases eq
  have eq := Except.ok.inj (vd.symm.trans id)
  cases eq
  have reads : observe src = .ok (names ms,names ps) :=
    observe_from_reads input main plt hi vr profile sy hm hp
  refine ⟨reads,?_⟩
  have checks := Bool.and_eq_true_iff.mp checked
  have ranges := Bool.and_eq_true_iff.mp checks.1
  apply observe_frame input idx main plt targetInput vr profile sy (symbols_fit sy) hm hp
  · intro r present i
    apply frame.2
    intro w hw
    have c := List.all_eq_true.mp ranges.1 r (by simp [present])
    have c := of_decide_eq_true (List.all_eq_true.mp c w hw)
    have := i.isLt
    change r.extent.size=0 ∨ r.extent.offset+r.extent.size ≤ w.1 ∨ w.1+w.2 ≤ r.extent.offset at c
    rcases c with z|l|r <;> omega
  · intro r present i
    apply frame.2
    intro w hw
    have c := List.all_eq_true.mp ranges.2 r (by simp [present])
    have c := of_decide_eq_true (List.all_eq_true.mp c w hw)
    have := i.isLt
    change r.extent.size=0 ∨ r.extent.offset+r.extent.size ≤ w.1 ∨ w.1+w.2 ≤ r.extent.offset at c
    rcases c with z|l|r <;> omega
  · apply List.all_eq_true.mpr
    intro w hw
    apply List.all_eq_true.mpr
    intro d hd
    exact List.all_eq_true.mp (List.all_eq_true.mp checks.2 w hw) d (List.mem_append_left _ hd)
  · apply List.all_eq_true.mpr
    intro w hw
    apply List.all_eq_true.mpr
    intro d hd
    exact List.all_eq_true.mp (List.all_eq_true.mp checks.2 w hw) d (List.mem_append_right _ hd)
  · exact frame
end ElfDenotation.RelocationNames
