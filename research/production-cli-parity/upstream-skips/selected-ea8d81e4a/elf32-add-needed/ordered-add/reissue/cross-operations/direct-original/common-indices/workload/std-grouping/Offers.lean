import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView StoredNeeded OrderedAdd NeededIndex

def physical (src : ByteArray) : Except String (Format × List Demand × List Span) := do
  let some q := dependencyCursor src | throw "missing cursor"
  let some s ← MappedRequirements.elect src | throw "missing roles"
  let v := s.view
  let dyn ← v.section src ".dynamic"
  let linked ← v.format.rows src dyn.file
  let names := s.linked.toList.filter (·.1 == 1)
  let ids := linked.toList.filterMap fun (tag,n) => if tag == 1 then some n else none
  let fixed ← v.activeRuntimeRows src q.pos q.len (some s.layers)
  let edit := DependencyEdit.request [] [] [("libbar.so".toUTF8,"libfoo.so".toUTF8)]
  let mut offers ← neededSlots src v.format dyn.file.pos linked (ids.zip (names.map Prod.snd)) edit
  for (va,rows) in (q.pos,fixed) :: s.roles.map (·.dynamic) do
    let span ← v.runtimeOrigin (some s.layers) src va ((rows.size+1)*v.format.dynamic.size)
    offers := offers ++ (← neededSlots src v.format span.pos rows (← mappedNames src s.layers rows) edit)
  need (offers.all Sum.isRight) "requires balanced offers"
  return (v.format, offers.filterMap Sum.getRight?, v.compactionReads dyn)
