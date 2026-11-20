import FullRoleDemands
open Patchelf.Elf ClassView CacheRoles
private def check (src : ByteArray) : Except String Nat := do
  let some s ← pathNameSource src | throw "absent source"
  let mut count := 0
  for (_,rs) in s.worlds do
    for r in rs do
      unless (needs r.rows).isEmpty do throw "expected no VERNEED"
      unless (← PathVersionNeeds.role src s.view r).isEmpty do throw "unexpected demand"
      let duplicate := {r with rows := r.rows ++ #[(0x6ffffffe,0),(0x6ffffffe,0)]}
      let .error "duplicate runtime VERNEED" := PathVersionNeeds.role src s.view duplicate
        | throw "duplicate tag did not refuse"
      count := count+1
  return count
def main (args : List String) : IO Unit := do
  for a in args do
    let n ← IO.ofExcept (check (← IO.FS.readBinFile a))
    unless n == 10 do throw (IO.userError "expected ten roles")
    IO.println s!"{n} absent declarations, {n} duplicate-selector refusals"
