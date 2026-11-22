import Patchelf.Elf.Validate

open Patchelf.Elf

inductive Reading where
  | named
  | elected (dynamicIndex symbolIndex : Nat)

@[noinline] def observe (reading : Reading) (bs : ByteArray) : Except ValidateFailure Unit :=
  match reading with
  | .named => validateBytes bs
  | .elected d s => validateBytesAtPools bs d s

def describe : Except ValidateFailure Unit → String
  | .ok () => "ok"
  | .error e => reprStr e

def main (args : List String) : IO Unit := do
  let count :: d :: s :: paths := args | throw <| IO.userError "COUNT D S FILE..."
  let n ← count.toNat?.elim (throw <| IO.userError "bad count") pure
  let reading := if d == "-" then Reading.named else .elected d.toNat! s.toNat!
  let inputs ← paths.toArray.mapM fun path => IO.FS.readBinFile (System.FilePath.mk path)
  if inputs.size < 2 then throw <| IO.userError "need two distinct inputs"
  for bs in inputs do IO.println (describe (observe reading bs))
  let begin ← IO.monoNanosNow
  let mut accepted := 0
  for i in [:n] do
    if (observe reading inputs[i % inputs.size]!).isOk then accepted := accepted + 1
  let delta := (← IO.monoNanosNow) - begin
  IO.println s!"{accepted} {delta}"
