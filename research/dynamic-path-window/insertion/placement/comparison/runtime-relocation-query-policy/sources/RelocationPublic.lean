import RelocationChoiceEffect
import RelocationUseful
namespace ElfDenotation.RelocationNames
-- The observation policy is intentionally an implicit module-wide parameter.
set_option linter.concreteInstances false
variable [QueryPolicy]
open Growth Growth.FormatSpec LocalRoles RoleCore RuntimeSymbolBindings TypedRelocations

theorem observe_plan (p : Plan src) : observe src = .ok (names p.main,names p.plt) := by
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
  exact observe_from_reads input main plt hi vr profile sy hm hp

/-- Existing requested string/declared-symbol effect, together with the actual
ordered runtime MAIN/PLT relocation-referenced ordinal/name observations. -/
def Effect (src dst : Buffer) (text : Text) : Prop :=
  SymbolRunpathChoice.Effect src dst text ∧ ∃ observations,
    observe src = .ok observations ∧ observe dst = .ok observations

/-- Independent source resources imply actual existing-writer success and the
stronger interpreted effect; no emitted reader/check success is an assumption. -/
theorem useful (ready : Ready src text) :
    ∃ result, RelocationNames.set src text = .ok result ∧ Effect src result.target text := by
  obtain ⟨result,ran⟩ := set_success ready
  refine ⟨result,ran,result.effect,_,observe_plan ready.plan,?_⟩
  exact (set_retains ran).trans (observe_plan ready.plan)
end ElfDenotation.RelocationNames
