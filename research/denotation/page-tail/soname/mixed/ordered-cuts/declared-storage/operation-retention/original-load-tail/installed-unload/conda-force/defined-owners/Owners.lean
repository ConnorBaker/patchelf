import Patchelf.Elf.MappedPathSet
open Patchelf Elf ClassView MappedPathSet
def evidence (a b : ByteArray) : Except String String := do
  let some s ← pathNameSource a | throw "no original"
  let some t ← pathNameSource b | throw "no final"
  let x ← ownedSectionSymbols a
  let y ← ownedSectionSymbols b
  let keep (v : View) := fun (row : Nat × Nat × Nat × Nat × Nat) => let (k,i,j,typ,off) := row; 
    ((v.sections[k]?).map ClassView.Section.kind,i,(v.sections[j]?).map (fun (z : ClassView.Section) => (z.kind,z.addr,z.file.len)),typ,off)
  return s!"import={repr (PathVersionNeeds.check a s b t)} ownerCount={x.size}/{y.size} exact={x==y} ownerByAddr={x.map (keep s.view) == y.map (keep t.view)}"
def main (xs : List String) : IO Unit := do
  for pair in xs do
    let [a,b] := pair.splitOn "=" | throw (IO.userError "expected file=file")
    IO.println s!"{pair} {← IO.ofExcept (evidence (← IO.FS.readBinFile a) (← IO.FS.readBinFile b))}"
