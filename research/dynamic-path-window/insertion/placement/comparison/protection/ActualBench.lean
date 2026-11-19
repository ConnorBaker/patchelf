import PrefixSlackCsimp
open ElfDenotation Growth LocalRoles RoleCore SharedFormat SharedDocument
open ElfDenotation.GapInsertion

def timed (name : String) (reps : Nat) (f : Nat → Nat) : IO Unit := do
  let start ← IO.monoNanosNow
  let mut sum := 0
  for k in [:reps] do
    sum := sum + f k
  let elapsed := (← IO.monoNanosNow) - start
  IO.println s!"{name}:ns={elapsed};sum={sum}"

def main (args : List String) : IO Unit := do
  let [input] := args | throw (IO.userError "input")
  let src := Buffer.ofByteArray (← IO.FS.readBinFile input)
  let before ← match DirectBoundary.readBoundary src with
    | .ok x => pure x
    | .error e => throw (IO.userError e)
  let [(rw,wi)] := before.image.programs.zipIdx.filter (fun (p,_) => p.kind.val == 1 && p.flags.val == 6)
    | throw (IO.userError "RW")
  let [(relro,li)] := before.image.programs.zipIdx.filter (fun (p,_) => p.kind.val == 0x6474e552)
    | throw (IO.userError "RELRO")
  timed "actual-list" 1000 (fun k => prefixSlackList src before.image rw relro wi li (448+k%2))
  timed "actual-csimp" 1000 (fun k => prefixSlack src before.image rw relro wi li (448+k%2))
  let zeros := Buffer.ofByteArray ⟨Array.replicate 1100000 0⟩
  let emptyRW := { rw with offset := ⟨1000000,by decide⟩, address := ⟨1000000,by decide⟩, fileSize := ⟨8192,by decide⟩, memorySize := ⟨8192,by decide⟩ }
  let emptyRelro := { relro with fileSize := ⟨8192,by decide⟩, memorySize := ⟨8192,by decide⟩ }
  timed "full-predicate-list" 3 (fun k => prefixSlackList zeros before.image emptyRW emptyRelro wi li (8191+k%2))
  timed "full-predicate-csimp" 3 (fun k => prefixSlack zeros before.image emptyRW emptyRelro wi li (8191+k%2))
