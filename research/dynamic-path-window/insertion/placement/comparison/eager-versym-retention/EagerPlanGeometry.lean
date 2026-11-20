import EagerVersionInputs
import RoleGeometryTransport
import RelocationUseful
namespace ElfDenotation.EagerVersym
-- Each public caller elects its own query policy.
set_option linter.concreteInstances false
open Growth Growth.FormatSpec ScalarDescriptionProbe TypedRelocations RuntimeRoles RuntimeSymbolBindings RelocationNames

private theorem spanFrame (r : Range src order programs role)
    (clear : rangeClear r writes=true) (fr : SymbolRunpathChoice.Framed src dst writes) :
    ∀ i : Fin r.extent.size, dst.byte (r.extent.offset+i.val)=src.byte (r.extent.offset+i.val) := by
  intro i
  apply fr.2
  intro w hw
  have split := of_decide_eq_true (List.all_eq_true.mp clear w hw)
  change r.extent.offset+r.extent.size ≤ w.1 ∨ w.1+w.2 ≤ r.extent.offset at split
  have := i.isLt
  rcases split with l|r <;> omega

/-- Geometry of each re-elected role, preserving presence even at zero length. -/
theorem plan_views [QueryPolicy] (p : Plan src) (idx : Fin (256^8))
    (targetInput : readInput dst = .ok (append p.input idx))
    (checked : clear p writes=true) (frame : SymbolRunpathChoice.Framed src dst writes) :
    ∃ v : View dst, capture dst = .ok v ∧ roleData v.main=roleData p.roles.main ∧
      roleData v.plt=roleData p.roles.plt := by
  rcases p with ⟨⟨o,h,ps,rows,m,t,vh,vp,vd,vr⟩,input,sym,ms,ts,prof,hi,hs,hm,ht⟩
  obtain ⟨ih,ip,id⟩ := input_stages hi
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj (vh.symm.trans ih))
  cases Except.ok.inj (vp.symm.trans ip)
  cases Except.ok.inj (vd.symm.trans id)
  have a := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1
  obtain ⟨m',t',got,gm,gt⟩ := discover_transport (dst:=dst) (nextPrograms:=input.programs) vr
    (next:=(append input idx).rows)
    (fun k hk => role_selector_append input idx k (by simp at hk; omega))
    (fun r hr => readRange_frame r frame.1 (spanFrame r (List.all_eq_true.mp a.1 r (by simp [hr])) frame))
    (fun r hr => readRange_frame r frame.1 (spanFrame r (List.all_eq_true.mp a.2 r (by simp [hr])) frame))
  exact ⟨_,capture_from_input targetInput got,gm,gt⟩

theorem plan_retains [QueryPolicy] (p : Plan src) (idx : Fin (256^8))
    (targetInput : readInput dst = .ok (append p.input idx)) (checked : clear p writes=true)
    (eager : permits p.roles writes=true) (frame : SymbolRunpathChoice.Framed src dst writes) :
    ∃ val, observe src = .ok val ∧ observe dst = .ok val := by
  obtain ⟨v',read,hm,hp⟩ := plan_views p idx targetInput checked frame
  exact observe_appended p.roles v' idx (capture_view p.roles) read p.inputRead targetInput hm hp eager frame
end ElfDenotation.EagerVersym
