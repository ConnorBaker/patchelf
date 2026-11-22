import Patchelf.CLI.Flags
open Patchelf Elf ClassView CLI
def optionAt (index : Nat) (byte : UInt8) : StoredAlternative := fun _ _ file spans => do
  if h : index < file.size ∧ spans.any (fun s => s.pos ≤ index && index < s.pos+s.len) then
    return some (⟨⟨index,h.1⟩,h.2⟩,byte)
  else none
def main (args : List String) : IO Unit := do
  let [file] := args | return
  let b ← IO.FS.readBinFile file
  let e ← IO.ofExcept ((parse b).mapError reprStr)
  let some s ← IO.ofExcept (pathNameSource b) | return
  let (words,frame,spans) ← IO.ofExcept (originalStoredRows b "sampled".toUTF8 e.elf s)
  let a : FlagArgs := {values:=[("--set-rpath",.inr "sampled".toUTF8)],files:=#[file]}
  for index in [120,343] do
    let candidate := storedOffer b "sampled".toUTF8 words frame spans (optionAt index 65)
    let granted := (admittedStored? a {} b (optionAt index 65)).isSome
    IO.println (repr (index,candidate.map (·.size),candidate >>= fun raw => (pathOrNeededBytes a {} b raw).map (fun q => q.1.size),granted))
