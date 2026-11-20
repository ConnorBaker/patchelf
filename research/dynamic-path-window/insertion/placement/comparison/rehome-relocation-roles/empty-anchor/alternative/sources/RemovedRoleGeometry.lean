import RemovalPlanFrame
import RoleGeometryRead
import DynamicEntryLaws
import RelocationPlan
namespace ElfDenotation.RelocationNames
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore TypedRelocations RuntimeSymbolBindings
open NameOnly.RuntimeCore RuntimeTrailingRemoval CommonRemoval UsefulConstruction


theorem updated_selector (s : Input) (tag : Nat) (noR : tag ≠ 15) (noRun : tag ≠ 29) :
    RuntimeRoles.selector (updated s).rows tag = RuntimeRoles.selector s.rows tag :=
  selector_filter s.rows tag retained (by intro row _ h; simp [retained,h,noR,noRun])

theorem removed_discover (plan : CommonRemoval.Plan src) (old : readInput src = .ok s)
    (roles : RuntimeRoles.discover src s.order s.programs s.rows = .ok (m,p))
    (mc : ∀ r, m=some r → rangeClear r plan.writes = true)
    (pc : ∀ r, p=some r → rangeClear r plan.writes = true) :
    ∃ a b, RuntimeRoles.discover (CommonRemoval.realize plan).target s.order s.programs (updated s).rows = .ok (a,b) ∧
      roleGeometry a = roleGeometry m ∧ roleGeometry b = roleGeometry p := by
  have frame := (CommonRemoval.actual_frame plan old).2
  have sels (tag : Nat) (member : tag ∈ [7,8,9,23,2,20]) :
      RuntimeRoles.selector (updated s).rows tag = RuntimeRoles.selector s.rows tag := by
    apply updated_selector <;> simp only [List.mem_cons,List.mem_nil_iff,or_false] at member <;> omega
  have transport {role} (r : RuntimeRoles.Range src s.order s.programs role) (clear : rangeClear r plan.writes = true) :
      ∃ f, RuntimeRoles.readRange (CommonRemoval.realize plan).target s.order s.programs role r.extent.address
        r.extent.size = .ok f ∧ f.rows = r.rows := by
    apply readRange_frame r frame.1
    intro j
    apply frame.2
    intro w hw
    have a := of_decide_eq_true (List.all_eq_true.mp clear w hw)
    have b := j.isLt
    rcases a with zero|left|right <;> omega
  exact discover_transport roles sels (fun r h => transport r (mc r h)) (fun r h => transport r (pc r h))

theorem public_removed_geometry
    {symbolNames : List Name} (old : readInput src = .ok s)
    (source : SymbolRunpathChoice.observe src = .ok ((path::paths,other),symbolNames))
    (plan : CommonRemoval.Plan src) (elected : CommonRemoval.qualify src = .ok plan)
    (roles : RuntimeRoles.discover src s.order s.programs s.rows = .ok (m,p))
    (mc : ∀ r, m=some r → rangeClear r plan.writes = true)
    (pc : ∀ r, p=some r → rangeClear r plan.writes = true) :
    ∃ result, StableRemoval.remove src = .ok result ∧
      geometry src = .ok (roleGeometry m,roleGeometry p) ∧ geometry result.target = geometry src := by
  have new := (CommonRemoval.actual_frame plan old).1
  obtain ⟨a,b,fresh,am,bp⟩ := removed_discover plan old roles mc pc
  obtain ⟨o1,o2,o3⟩ := input_stages old
  obtain ⟨n1,n2,n3⟩ := input_stages new
  have before := read_geometry o1 o2 o3 roles
  have after := read_geometry n1 n2 n3 fresh
  have did : CommonRemoval.remove src = .ok (CommonRemoval.realize plan) := by simp [CommonRemoval.remove,elected]
  exact ⟨_,StableRemoval.changed did source,before,by
    change geometry (CommonRemoval.realize plan).target = geometry src
    rw [after,before]
    exact congrArg Except.ok (Prod.ext am bp)⟩
end ElfDenotation.RelocationNames
