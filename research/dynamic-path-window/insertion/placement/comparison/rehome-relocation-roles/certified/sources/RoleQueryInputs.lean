import QueryObservationTransport
import RoleGeometryRead
import RelocationObservationFrame
namespace ElfDenotation.RelocationNames
open Growth LocalRoles RoleCore RuntimeSymbolBindings TypedRelocations

theorem geometry_of_input (input : readInput file = .ok s) :
    geometry file = (RuntimeRoles.discover file s.order s.programs s.rows).map
      (fun pair => (roleGeometry pair.1,roleGeometry pair.2)) := by
  obtain ⟨head,ps,dy⟩ := input_stages input
  cases eq : RuntimeRoles.discover file s.order s.programs s.rows with
  | error err =>
    have attachError {α : Type} {x : Except String α} (bad : x = .error err) : MonadAttach.attach x = .error err := by cases bad; rfl
    simp only [geometry,RuntimeRoles.capture,SharedLoadGeometry.attach_ok _ head,SharedLoadGeometry.attach_ok _ ps,
      SharedLoadGeometry.attach_ok _ dy,attachError eq,Except.map,Bind.bind,Except.bind]
  | ok rs => exact read_geometry head ps dy eq

theorem equal_rows {a : Option (RuntimeRoles.Range src o programs role)}
    {b : Option (RuntimeRoles.Range dst o' programs' role)} (eq : roleGeometry a = roleGeometry b) :
    optionRows a = optionRows b := by cases a <;> cases b <;> simp_all [roleGeometry,optionRows]

set_option linter.concreteInstances false
variable [QueryPolicy]
theorem queries_of_geometry (same : geometry dst = geometry src)
    (oi : readInput src = .ok s) (ni : readInput dst = .ok t)
    (os : symbols src s = .ok sym) (ns : symbols dst t = .ok sym')
    (prof : supported s.rows = true) (prof' : supported t.rows = true)
    (roles : RuntimeRoles.discover src s.order s.programs s.rows = .ok (m,p))
    (checks : ∀ rs ∈ [optionRows m,optionRows p], rs.all QueryPolicy.supported = true ∧
      ∀ n ∈ ordinals rs, agreesAt src dst s t sym sym' n) :
    ∃ value, observe src = .ok value ∧ observe dst = .ok value := by
  rw [geometry_of_input oi,geometry_of_input ni,roles] at same
  cases nrole : RuntimeRoles.discover dst t.order t.programs t.rows with
  | error err => simp [nrole,Except.map] at same
  | ok a =>
    obtain ⟨x,y⟩ := a
    have g := Except.ok.inj (by simpa only [nrole,Except.map] using same)
    obtain ⟨gx,gy⟩ := Prod.mk.inj g
    have main := checks _ (List.mem_cons_self)
    have plt := checks (optionRows p) (by simp)
    obtain ⟨a,b,ha,hb,ab⟩ := read_observed_names main.1 main.1 rfl main.2
    obtain ⟨c,d,hc,hd,cd⟩ := read_observed_names plt.1 plt.1 rfl plt.2
    refine ⟨(names a,names c),observe_from_reads _ _ _ oi roles prof os ha hc,?_⟩
    rw [ab,cd]
    exact observe_from_reads t x y ni nrole prof' ns ((equal_rows gx) ▸ hb) ((equal_rows gy) ▸ hd)
end ElfDenotation.RelocationNames
