import RemovalPlanFrame
import RoleQueryInputs
namespace ElfDenotation.CommonRemoval
open Growth LocalRoles RoleCore DirectBoundary RuntimeSymbolBindings SharedDynamicFormat

/-- Every policy available on a tight leading table writes inside its old live-row area. -/
theorem writes_inside (before : Boundary src) (success : readBoundary src = .ok before) (g : Leading before first tail)
    (plan : Plan src) : ∀ w ∈ plan.writes,
    before.image.layout.program.offset.val ≤ w.1 ∧
    w.1+w.2 ≤ before.image.layout.program.offset.val+(before.image.layout.program.fileSize.val-16) := by
  have input : readInput src = .ok (ofBoundary before) := (lead_reads before g).1
  obtain ⟨_,_,_,dy⟩ := stages input
  cases plan with
  | leading ctx b f t read res clears =>
    cases Except.ok.inj (success.symm.trans read)
    simp [Plan.writes,firstWrites]
  | trailing c p kept last de res clears =>
    have eq := Except.ok.inj (c.inputRead.symm.trans input)
    have owner := congrArg Input.owner eq
    have hp := congrArg Input.programs eq
    have ho := congrArg Input.order eq
    have raw := (decode_sound _ de).1
    rw [hp,ho] at raw
    have rows := Except.ok.inj (raw.symm.trans dy)
    have count := congrArg List.length ((res.rows.symm.trans rows).trans g.rows)
    simp only [List.length_append,List.length_cons,List.length_nil] at count
    intro w member
    simp only [Plan.writes,lastWrites,List.mem_singleton] at member
    subst w
    rw [owner]
    change before.image.layout.program.offset.val ≤ before.image.layout.program.offset.val+kept.length*16 ∧
      (before.image.layout.program.offset.val+kept.length*16)+8 ≤ _
    rw [g.extent]
    omega
end ElfDenotation.CommonRemoval
