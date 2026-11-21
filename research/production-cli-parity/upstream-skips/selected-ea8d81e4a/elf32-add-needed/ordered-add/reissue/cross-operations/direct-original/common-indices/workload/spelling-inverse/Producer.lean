import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView StoredNeeded OrderedAdd NeededIndex

def prepare (src : ByteArray) : Except String (Format × List (Nat × Array Row × List (Nat × ByteArray))) := do
  let some q := dependencyCursor src | throw "missing cursor"
  let some s ← MappedRequirements.elect src | throw "missing roles"
  let v := s.view
  let dyn ← v.section src ".dynamic"
  let linked ← v.format.rows src dyn.file
  let names := s.linked.toList.filter (·.1 == 1)
  let ids := linked.toList.filterMap fun (tag,n) => if tag == 1 then some n else none
  let fixed ← v.activeRuntimeRows src q.pos q.len (some s.layers)
  let mut roles := [(dyn.file.pos,linked,ids.zip (names.map Prod.snd))]
  for (va,rows) in (q.pos,fixed) :: s.roles.map (·.dynamic) do
    let span ← v.runtimeOrigin (some s.layers) src va ((rows.size+1)*v.format.dynamic.size)
    roles := (span.pos,rows,← mappedNames src s.layers rows)::roles
  return (v.format,roles)

def ticks : IO Nat := do
  let stat ← IO.FS.readFile "/proc/self/stat"
  let cols := ((stat.splitOn ") ").getLast!).splitOn " "
  return cols[11]!.toNat! + cols[12]!.toNat!

def main (args : List String) : IO Unit := do
  let [file, text, loops] := args | throw (IO.userError "source replacement repetitions")
  let src ← IO.FS.readBinFile file
  let (f,rs) ← IO.ofExcept (prepare src)
  let edit := DependencyEdit.request [] [] [("libbar.so".toUTF8,text.toUTF8)]
  let mut total := 0
  let cpu ← ticks
  let ts ← IO.monoNanosNow
  for _ in [:loops.toNat!] do
    for (pos,rows,ns) in rs do
      let result ← IO.ofExcept (neededSlots src f pos rows ns edit)
      total := total+result.length
  IO.println s!"{total} offers {((← IO.monoNanosNow)-ts)/1000} us {((← ticks)-cpu)} ticks"
