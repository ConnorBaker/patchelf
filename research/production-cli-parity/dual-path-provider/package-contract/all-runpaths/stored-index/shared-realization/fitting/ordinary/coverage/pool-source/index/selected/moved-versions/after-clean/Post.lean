import Patchelf.Elf.MappedPathSet
open Patchelf Elf ClassView MappedPathSet PathVersionNeeds
def unitOf (e : Except String α) : Except String Unit := e.map (fun _ => ())
def test (src out : ByteArray) : Except String String := do
  let some s ← pathNameSource src | throw "no source"
  let some t ← pathNameSource out | throw "no target"
  let d ← atSource src s
  let e ← atSource out t
  let a := importsAt src s d
  let b := importsAt out t e
  let l := s.worlds.map (fun x => (x.1,x.2.map (·.uses.size)))
  let diff ← match a,b with
    | .ok aa,.ok bb => do
      let some (_,x::_) := aa.head? | return "no first original role"
      let some (_,y::_) := bb.head? | return "no first final role"
      let mismatches := (x.zip y).filter (fun (l,r) => !(l==r))
      let some (l,_) := mismatches[0]? | pure "zero differing imports"
      pure s!"{mismatches.size} differing imports in first role; first ordinal={l.2.2.1}, name={String.fromUTF8? l.2.2.2.name}"
    | _,_ => pure "no pair of successful imports"
  return s!"{diff}; source and target demands equal={d==e}; source import={repr (unitOf a)}, fresh import={repr (unitOf b)}, checker={repr (PathVersionNeeds.check src s out t)}, uses={l}"
def main (args : List String) : IO Unit := do
  let [a,b] := args | throw (IO.userError "two paths")
  IO.println (← IO.ofExcept (test (← IO.FS.readBinFile a) (← IO.FS.readBinFile b)))
