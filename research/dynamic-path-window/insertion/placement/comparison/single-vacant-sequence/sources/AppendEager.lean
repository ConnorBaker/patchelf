import AppendedRoleGeometry
import EagerPlanGeometry
namespace ElfDenotation.AppendEager
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore RuntimeSymbolBindings RelocationNames
open TypedRelocations RuntimeRoles EagerVersym
local instance : QueryPolicy := aarch64Names

theorem composed_frame (first : SymbolRunpathChoice.Framed src middle writes)
    (next : SymbolRunpathChoice.Framed middle dst [(atByte,8)]) (slot : (atByte,16) ∈ writes) :
    SymbolRunpathChoice.Framed src dst writes := by
  refine ⟨next.1.trans first.1,?_⟩
  intro i away
  have h := away (atByte,16) slot
  have outside : i < atByte ∨ atByte+8 ≤ i := by omega
  exact (next.2 i (by intro w hw; obtain rfl := List.mem_singleton.mp hw; exact outside)).trans (first.2 i away)

theorem final_eager (p : RelocationNames.Plan src) (idx : Fin (256^8))
    (input : readInput dst = .ok (CommonRemoval.updated (append p.input idx)))
    (geo : RelocationNames.geometry dst=RelocationNames.geometry src)
    (checked : EagerVersym.permits p.roles writes = true)
    (frame : SymbolRunpathChoice.Framed src dst writes) :
    ∃ value, EagerVersym.observe src = .ok value ∧ EagerVersym.observe dst = .ok value := by
  have oldGeometry : RelocationNames.geometry src = .ok (roleGeometry p.roles.main,roleGeometry p.roles.plt) := by
    simp only [RelocationNames.geometry,capture_view p.roles,Bind.bind,Except.bind,Pure.pure,Except.pure]
  have elected := geo.trans oldGeometry
  unfold RelocationNames.geometry at elected
  cases fresh : RuntimeRoles.capture dst with
  | error e => simp only [fresh,Bind.bind,Except.bind] at elected; contradiction
  | ok v =>
    simp only [fresh,Bind.bind,Except.bind,Pure.pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at elected
    obtain ⟨gm,gt⟩ := elected
    change roleData v.main=roleData p.roles.main at gm
    change roleData v.plt=roleData p.roles.plt at gt
    have old := view_input_fields p.roles p.inputRead
    have target := view_input_fields v input
    have queriesEq : queries v = queries p.roles := by
      simp only [queries,gm,gt,target.2.2.2,old.2.2.2,
        updated_selector (append p.input idx) 0x6ffffff9 (by decide) (by decide),
        updated_selector (append p.input idx) 0x6ffffff0 (by decide) (by decide),
        role_selector_append p.input idx 0x6ffffff9 (by decide),
        role_selector_append p.input idx 0x6ffffff0 (by decide)]
    rw [observe_of_capture (capture_view p.roles),observe_of_capture fresh]
    exact observeView_frame p.roles v (target.1.trans old.1.symm)
      (target.2.2.1.trans old.2.2.1.symm) queriesEq checked frame

end ElfDenotation.AppendEager
