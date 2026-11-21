import ZeroCases
open Patchelf.Elf.ClassView LoadedFrame ZeroCases

/-- Replace the legacy covering-LOAD shortcut outright and keep its materializer. -/
def endpointOnly (v : View) (src : ByteArray) (ls : List LoadPages) (s : Span) :
    Except String (Nat × Option ByteArray) := do
  if zeroFillCovers ls s then return (s.len,none)
  let bytes ← v.runtimeBytes (some ls) src s.pos s.len
  return (s.len,if bytes.data.all (· == 0) then none else some bytes)

-- The empty malformed query has a vacuously true certificate and an out-of-range address.
#guard (endpointOnly v (data 73) [] ⟨2^64+1,0⟩).isOk
#guard !(objectPayload v (data 73) [] ⟨2^64+1,0⟩).isOk
-- The existing single-LOAD fast path admits an out-of-range object if called directly.
#guard (Baseline.objectPayload v (data 73) [bss (2^64) 8192] ⟨2^64,8192⟩).isOk
#guard !(decide ((2^64+8192 : Nat) ≤ 256^v.format.word))

private def run (label : String) (ls : List LoadPages) (span : Nat → Span) (n : Nat) : IO Unit := do
  for (name,f) in [("baseline",Baseline.objectPayload),("all-endpoints",endpointOnly),("patch",objectPayload)] do
    let begin ← IO.monoNanosNow
    let mut accepted := 0
    for i in [:n] do
      if (f v (data 73) ls (span i)).isOk then accepted := accepted+1
    let finish ← IO.monoNanosNow
    IO.println s!"{label} {name} {accepted}/{n} {(finish-begin)/n} ns/call"

def main : IO Unit := do
  let chunks := (List.range 32).map fun i => bss (4096*i) 4096
  let extent := 4096*32
  let span := fun i => Span.mk (i%2) (extent-i%2)
  run "one-cover" (chunks ++ [bss 0 extent]) span 200
  run "split" chunks span 50
  run "bounded-mixed" (overlay true) (fun i => ⟨4095,2+i%2⟩) 500
