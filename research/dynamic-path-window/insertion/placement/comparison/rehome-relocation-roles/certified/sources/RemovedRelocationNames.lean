import RemovedRoleGeometry
import RelocationPlanFrame
namespace ElfDenotation.RelocationNames
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore TypedRelocations RuntimeSymbolBindings
open NameOnly.RuntimeCore RuntimeTrailingRemoval CommonRemoval

theorem geometry_rows {a : Option (RuntimeRoles.Range src o ps role)}
    {b : Option (RuntimeRoles.Range dst n qs role)} (eq : roleGeometry a = roleGeometry b) :
    optionRows a = optionRows b := by
  cases a <;> cases b <;> simp_all [roleGeometry,optionRows]

private theorem removed_symbols (old : symbols src s = .ok sy) (same : dst.size = src.size) :
    symbols dst (updated s) = .ok sy := by
  have coords : coordinates (updated s) = coordinates s := by
    simp only [coordinates,show (updated s).rows=s.rows.filter retained from rfl]
    rw [show selector (s.rows.filter retained) 11=selector s.rows 11 from updated_selector s 11 (by decide) (by decide),
      show selector (s.rows.filter retained) 6=selector s.rows 6 from updated_selector s 6 (by decide) (by decide),
      show selector (s.rows.filter retained) 5=selector s.rows 5 from updated_selector s 5 (by decide) (by decide),
      show selector (s.rows.filter retained) 10=selector s.rows 10 from updated_selector s 10 (by decide) (by decide)]
  have eq : symbols dst (updated s) = symbols dst (append s 0) := by
    simp only [symbols,coords,coordinates_append]
    rfl
  exact eq.trans (symbols_append s 0 same old)

set_option linter.concreteInstances false
variable [QueryPolicy]

theorem removed_name_queries {declared : List Name} (old : readInput src = .ok s)
    (source : SymbolRunpathChoice.observe src = .ok ((path::paths,other),declared))
    (plan : CommonRemoval.Plan src) (elected : CommonRemoval.qualify src = .ok plan)
    (roles : RuntimeRoles.discover src s.order s.programs s.rows = .ok (m,p))
    (mc : ∀ r, m=some r → rangeClear r plan.writes = true)
    (pc : ∀ r, p=some r → rangeClear r plan.writes = true)
    (profile : supported s.rows = true) (sy : symbols src s = .ok sym)
    (hm : readDemands src s sym (optionRows m) = .ok ms)
    (hp : readDemands src s sym (optionRows p) = .ok ps)
    (cm : demandsClear sym ms plan.writes = true) (cp : demandsClear sym ps plan.writes = true) :
    ∃ result, StableRemoval.remove src = .ok result ∧ observe src = .ok (names ms,names ps) ∧
      observe result.target = .ok (names ms,names ps) := by
  obtain ⟨new,frame⟩ := CommonRemoval.actual_frame plan old
  obtain ⟨a,b,fresh,am,bp⟩ := removed_discover plan old roles mc pc
  have sourceRead := observe_from_reads s m p old roles profile sy hm hp
  have prof : supported (updated s).rows = true := List.all_eq_true.mpr fun r h =>
    List.all_eq_true.mp profile r (List.mem_of_mem_filter h)
  have target := observe_from_reads (updated s) a b new fresh prof (removed_symbols sy frame.1)
    ((congrArg (readDemands (CommonRemoval.realize plan).target (updated s) sym) (geometry_rows am)).trans
      (readDemands_frame s sym hm (symbols_fit sy) cm frame 0))
    ((congrArg (readDemands (CommonRemoval.realize plan).target (updated s) sym) (geometry_rows bp)).trans
      (readDemands_frame s sym hp (symbols_fit sy) cp frame 0))
  have did : CommonRemoval.remove src = .ok (CommonRemoval.realize plan) := by simp [CommonRemoval.remove,elected]
  exact ⟨_,StableRemoval.changed did source,sourceRead,target⟩
end ElfDenotation.RelocationNames
