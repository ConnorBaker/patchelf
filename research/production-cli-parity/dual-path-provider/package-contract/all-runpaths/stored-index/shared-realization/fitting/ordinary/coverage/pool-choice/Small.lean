import License
open Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
def main : IO Unit := do
  let src := ByteArray.mk #[1,2,3]
  let check (label : String) (words : Words) (reads : List Span) (ok : Bool) : IO Unit := do
    let a := DynamicRows.write src words reads
    let b := LicenseTrial.write src words reads
    unless ((match a,b with | .ok x,.ok y => x == y | .error e,.error f => e == f | _,_ => false) && a.isOk == ok) do throw (IO.userError label)
    IO.println label
  check "equal shared byte" [(⟨1,1⟩,⟨#[2]⟩)] [⟨1,1⟩] true
  check "changed shared byte" [(⟨1,1⟩,⟨#[9]⟩)] [⟨1,1⟩] false
  check "equal shared writers" [(⟨1,1⟩,⟨#[9]⟩),(⟨1,1⟩,⟨#[9]⟩)] [] true
  check "conflicting writers" [(⟨1,1⟩,⟨#[9]⟩),(⟨1,1⟩,⟨#[0]⟩)] [] false
  check "adjacent" [(⟨1,1⟩,⟨#[9]⟩)] [⟨2,1⟩] true
  check "empty bounded read" [(⟨1,1⟩,⟨#[9]⟩)] [⟨3,0⟩] true
  check "empty unbacked read" [] [⟨4,0⟩] false
  check "bad word extent" [(⟨0,0⟩,⟨#[3]⟩)] [⟨2,1⟩] false
