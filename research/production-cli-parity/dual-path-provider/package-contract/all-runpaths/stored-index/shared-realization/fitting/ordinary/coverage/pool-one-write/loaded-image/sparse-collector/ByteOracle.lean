import Patchelf.Elf.PathVersionPlacement
open Patchelf Elf ClassView

def file (va off n : Nat) (readable := true) : LoadPages := ⟨⟨va,n⟩,off,⟨0,0⟩,readable,true⟩
def bss (va n : Nat) (readable := true) : LoadPages := ⟨⟨0,0⟩,0,⟨va,n⟩,readable,false⟩
def readByte (bytes : ByteArray) (ls : List LoadPages) (i : Nat) : Except String UInt8 := do
  let off ← initialOffset ls bytes.size i
  return (off.bind (bytes[·]?)).getD 0

def expand (p : ObjectPayload) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  for k in [:(p.1+4095)/4096] do
    out := out ++ (p.2[k]?).getD ⟨Array.replicate (min 4096 (p.1-4096*k)) 0⟩
  return out

def main (args : List String) : IO Unit := do
  let src ← IO.FS.readBinFile args[0]!
  let some roles ← IO.ofExcept (pathNameSource src) | throw (IO.userError "no roles")
  let bytes := ByteArray.mk #[65,0,66,0,0]
  let ps := [file 0 0 8,file 3 0 4,file 0 4094 4,bss 0 8,bss 2 3,file 2 0 1 false,bss 3 1 false]
  let mut trials := 0
  for first in ps do for second in ps do for third in ps do
    let layers := [first,second,third]
    for start in [:4] do for n in [:8] do
      let expected := (Array.range n).mapM (fun i => readByte bytes layers (start+i))
      let p := objectPayload roles.view bytes layers ⟨start,n⟩
      let ok := match p, expected with
        | .error x,.error y => x==y
        | .ok v,.ok a => (expand v).data == a
        | _,_ => false
      unless ok do throw (IO.userError s!"disagreement at {trials}: {start} {n}")
      trials := trials+1
  IO.println s!"{trials} actual-byte/outcome comparisons passed"
  let moved := ByteArray.mk #[9,9,65,0,66,0,0]
  let q ← IO.ofExcept (objectPayload roles.view bytes [file 0 0 5] ⟨0,5⟩)
  let p ← IO.ofExcept (objectPayload roles.view moved [file 5140 2 5] ⟨5140,5⟩)
  unless p == q do throw (IO.userError "equivalent address and file translations changed object")
  let shared := [bss 0 8201, file 4095 0 3, file 4100 0 1, bss 4096 1, file 4101 2 1]
  let pp ← IO.ofExcept (objectPayload roles.view bytes shared ⟨0,8201⟩)
  let slow ← IO.ofExcept ((Array.range 8201).mapM (readByte bytes shared))
  unless (expand pp).data == slow do throw (IO.userError "crossing includes disjoint updates or late zero")
  IO.println "translated VA and file origin, adjacent block and disjoint within-block updates passed"
  for (page,rs) in roles.worlds do
    let some role := rs.head? | throw (IO.userError "no mapped symbol role")
    let rows ← IO.ofExcept (MappedPathSet.runtimeObjects src roles role)
    let some obj := rows.find? (fun o => o.memory.len == 2^21) | throw (IO.userError "exported object missing")
    let result ← IO.ofExcept (objectPayload roles.view src role.layers obj.memory)
    IO.FS.writeBinFile (args[1]! ++ "." ++ toString page) (expand result)
    IO.println s!"{page} {result.1} {result.2.size} registered nonzero blocks"
