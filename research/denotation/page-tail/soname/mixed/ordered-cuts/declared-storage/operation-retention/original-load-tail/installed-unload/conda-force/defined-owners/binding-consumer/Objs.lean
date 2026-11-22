import Patchelf.Elf.MappedPathSet
open Patchelf Elf ClassView MappedPathSet

def change (v : View) (p : Nat × α) := ((v.sections[p.1]?).map Section.kind,p.2)
def changeRole (v : View) (r : List ObjectValue × List ObjectValue) := (r.1.map (change v),r.2)
def kinds (x : InitialObjectMeaning) (w : View) :=
  (x.1.map (change w), x.2.map fun (p,rs) => (p, List.map (changeRole w) rs))
def bench (b c : ByteArray) := do
  let some s ← pathNameSource b | throw "missing source"
  let some t ← pathNameSource c | throw "missing target"
  let x ← initialObjectsAt b s
  let y ← initialObjectsAt c t
  return (x.1.length,y.1.length,x.1==y.1, x.2==y.2, (kinds x s.view).1==(kinds y t.view).1,
    (kinds x s.view).2==(kinds y t.view).2)
def main (args : List String) : IO Unit := do
  let [s,t] := args | throw (IO.userError "source target")
  IO.println (repr (bench (← IO.FS.readBinFile s) (← IO.FS.readBinFile t)))
