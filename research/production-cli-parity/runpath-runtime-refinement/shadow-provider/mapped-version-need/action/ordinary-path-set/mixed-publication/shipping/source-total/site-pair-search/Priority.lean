import Patchelf.Elf.MixedPathSpelling
open Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.Elf.NeededReplacement

def main : IO Unit := do
  for n in [:258] do
    let starts := (List.range n).drop 1
    for old in [:259] do
      let previous := (old :: (starts.filter (· > old) ++ starts.filter (· < old))).filter (fun i => 0 < i && i < n)
      let (before,after) := starts.splitAt (old-1)
      unless previous == after ++ before do throw (IO.userError s!"{n}/{old}")
  let src := ByteArray.mk #[7]
  let a : Words := [(⟨0,1⟩,ByteArray.mk #[7])]
  let b : Words := [(⟨0,1⟩,ByteArray.mk #[8])]
  let force (w : Words) := Thunk.mk fun _ => some w
  unless (compatiblePair src [] [force a] [force b]).isNone do throw (IO.userError "conflict")
  unless (compatiblePair src [] [force a,force b] [force b,force a]).map Subtype.val == some (a++a) do
    throw (IO.userError "wrong winner")
  IO.println "66,822 order checks; incompatible overlap skipped; equal overlap wins in left-first order"
