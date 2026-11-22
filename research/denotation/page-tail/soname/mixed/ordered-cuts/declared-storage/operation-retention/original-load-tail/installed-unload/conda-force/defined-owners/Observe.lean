import Patchelf.Elf.MappedPathSet
open Patchelf Elf ClassView MappedPathSet PathVersionNeeds
def inspect (src out : ByteArray) : Except String String := do
  let some s ← pathNameSource src | throw "no source"
  let some t ← pathNameSource out | throw "no target"
  let d ← atSource src s
  let e ← atSource out t
  let a ← importsAt src s d
  let b ← importsAt out t e
  let mut log := [s!"demandsEqual={d==e} worlds={a.map Prod.fst}/{b.map Prod.fst} check={repr (PathVersionNeeds.check src s out t)}"]
  for ((w,rs),(_,ts)) in a.zip b do
    for (x,y) in rs.zip ts do
      let dif := (x.zip y).filter fun (l,r) => !(l==r)
      let norm := fun (l : Nat × Nat × Nat × Import) => (l.1,l.2.1,l.2.2.1,{ l.2.2.2 with retainedCell := none })
      let other := dif.filter fun (l,r) => !(norm l == norm r)
      log := log ++ [s!"world={w} counts={x.size}/{y.size} differences={dif.size} outsideCell={other.size} cells={dif.toList.map (fun (l,_) => (l.1,l.2.1,l.2.2.1))}"]
  return String.intercalate "\n" log
def main (args : List String) : IO Unit := do
  let [a,b] := args | throw (IO.userError "expected two files")
  IO.println (← IO.ofExcept (inspect (← IO.FS.readBinFile a) (← IO.FS.readBinFile b)))
