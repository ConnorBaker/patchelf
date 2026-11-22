import Patchelf.Elf.StoredNeeded
open Patchelf.Elf ClassView StoredNeeded

/-- Classify the permitted values of one additional byte with the real scalar writer. -/
def main : IO Unit := do
  let alphabet : List UInt8 := [0, 1, 2, 128, 255]
  let words : Words := [
    (⟨0,0⟩, ⟨#[]⟩), (⟨0,1⟩, ⟨#[0]⟩), (⟨0,1⟩, ⟨#[2]⟩), (⟨1,1⟩, ⟨#[1]⟩),
    (⟨0,2⟩, ⟨#[2,0]⟩), (⟨0,2⟩, ⟨#[1,1]⟩), (⟨1,2⟩, ⟨#[1,0]⟩), (⟨0,2⟩, ⟨#[0]⟩)]
  let originals : List ByteArray := [⟨#[0,1]⟩, ⟨#[2,0]⟩]
  let footprints : List (List Span) := [[], [⟨0,1⟩], [⟨1,1⟩], [⟨0,2⟩], [⟨2,0⟩], [⟨3,0⟩]]
  let plans := [] :: (words.map (fun a => [a]) ++ words.flatMap fun a => words.map fun b => [a,b])
  let mut counts := #[0,0,0]
  for src in originals do
    for plan in plans do
      let template := emit src plan
      for reads in footprints do
        for i in [:2] do
          let allowed := alphabet.filter fun b => decide (Licensed src ((⟨i,1⟩,⟨#[b]⟩)::plan) reads)
          let classIdx := if allowed.isEmpty then 0 else if allowed == alphabet then 1 else 2
          let base := decide (Licensed src plan reads)
          unless (!allowed.isEmpty == base) && (classIdx != 2 || allowed == [template[i]!]) do
            throw <| IO.userError s!"counterexample {repr (i,template[i]!,allowed,base)}"
          counts := counts.modify classIdx (·+1)
  IO.println s!"empty/full/fixed {counts}"
