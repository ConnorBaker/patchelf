import ImportGuard
open Patchelf Elf CLI ClassView PoolAppend

def test (src raw : ByteArray) (abi : UInt8) (force : Bool) := do
  let staged ← setClassOsAbi (← view src) src abi
  let o ← PoolAppend.original staged raw
  let q ← o.prepare (if force then 15 else 29) 4096
  let sample ← q.observe o
  let _ ← ImportPlacement.PreparedGuard src o q sample
  let certified ← ImportPlacement.atPrepared src raw (q.stage.model o) (q.rows o) sample
  return (q.stage.words.length, q.stage.delta, certified.val.map fun (row : I386Startup × I386Uses) =>
    (row.1.map (fun (d : ByteArray × Nat × List (Nat × Nat × Bool × ByteArray)) => (String.fromUTF8? d.1,d.2.1,d.2.2.map (fun (a : Nat × Nat × Bool × ByteArray) => (a.1,a.2.1,String.fromUTF8? a.2.2.2)))),
      match row.2 with | .inl _ => #[] | .inr us => us.map (fun (u : Nat × Nat × Nat × PathVersionNeeds.Import) => (u.1,u.2.1,u.2.2.1,String.fromUTF8? u.2.2.2.name))))

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "source required")
  let src ← IO.FS.readBinFile file
  for abi in [0,3] do
    for force in [false,true] do
      let value ← IO.ofExcept <| test src "$ORIGIN/libs".toUTF8 abi force
      IO.println s!"{abi} {force} {repr value}"
