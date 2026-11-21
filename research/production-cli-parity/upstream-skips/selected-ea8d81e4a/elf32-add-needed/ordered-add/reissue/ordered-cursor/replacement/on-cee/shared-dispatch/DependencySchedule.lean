import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView OrderedAdd StoredNeeded I386Image
namespace DependencySchedule
set_option maxHeartbeats 1000000
def gather (src : ByteArray) (q : Span)
    (e : OrderedAdd.DependencyEdit) : Except String (View × ClassView.Section × Words) := do
  let some s ← MappedRequirements.elect src | throw "missing dependency roles"
  let v := s.view
  let dyn ← v.section src ".dynamic"
  let linked ← v.format.rows src dyn.file
  let names := s.linked.toList.filter (·.1 == 1)
  let indices := linked.toList.filterMap fun (tag,n) => if tag == 1 then some n else none
  let mut ws ← neededSlots src v.format dyn.file.pos linked (indices.zip (names.map Prod.snd)) e
  let fixed ← v.activeRuntimeRows src q.pos q.len (some s.layers)
  for (va,rows) in (q.pos,fixed) :: s.roles.map (·.dynamic) do
    let span ← v.runtimeOrigin (some s.layers) src va ((rows.size+1)*v.format.dynamic.size)
    ws := ws ++ (← neededSlots src v.format span.pos rows (← OrderedAdd.mappedNames src s.layers rows) e)
  return (v,dyn,ws)


theorem gathered (src : ByteArray) (q : Span) (e : DependencyEdit) :
    dependencySlots src q e = (gather src q e >>= fun (v,d,ws) =>
      DynamicRows.write src ws (v.compactionReads d)) := by
  unfold dependencySlots gather
  cases z : MappedRequirements.elect src with
  | error why => rfl
  | ok s =>
    cases s with
    | none => rfl
    | some s => change _ = ((do let dyn ← s.view.section src ".dynamic"; _) >>= _); simp only [bind_assoc,pure_bind]; rfl
end DependencySchedule
