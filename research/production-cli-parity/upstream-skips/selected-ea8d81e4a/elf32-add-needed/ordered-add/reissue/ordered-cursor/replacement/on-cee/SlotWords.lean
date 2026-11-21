import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView StoredNeeded
namespace CursorProvider
set_option linter.unusedSimpArgs false
def schedule (src : ByteArray) (q : Span)
    (e : OrderedAdd.DependencyEdit) : Except String (Words × List Span) := do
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
  return (ws,v.compactionReads dyn)


theorem schedule_eq (src : ByteArray) (q : Span) (e : OrderedAdd.DependencyEdit) :
    dependencySlots src q e = (do let (ws,reads) ← schedule src q e; DynamicRows.write src ws reads) := by
  unfold dependencySlots schedule
  simp only [bind_assoc,pure_bind]
  congr 1
  funext s
  cases s <;> simp only [bind_assoc,pure_bind] <;> rfl
end CursorProvider
