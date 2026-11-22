import ReaderEquivalence
open Patchelf Elf ClassView
def main (args : List String) : IO Unit := do
  let [path,other] := args | throw (IO.userError "two sources")
  let left ← IO.FS.readBinFile path
  let right ← IO.FS.readBinFile other
  let batch := fun (read : ProgramTableUse → ByteArray → Except String (Option PathNameSource)) => do
    let before ← IO.monoNanosNow
    let mut total := 0
    for i in [0:15] do
      let b := if i%2==0 then left else right
      let some s ← IO.ofExcept (read .both b) | throw (IO.userError "absent")
      total := total+s.worlds.length+s.linked.size+s.symbols.size
    return (total,(← IO.monoNanosNow)-before)
  for (name,read) in [("old",ReaderComparator.previous),("shared",pathNameSourceFor),
                       ("shared",pathNameSourceFor),("old",ReaderComparator.previous)] do
    let (n,t) ← batch read
    IO.println s!"{name} {n} {t}"
