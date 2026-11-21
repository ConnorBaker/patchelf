import Patchelf.Elf.PathVersionPlacement
open Patchelf Elf ClassView MappedPathSet

def roster (path : String) : IO Unit := do
  let b ← IO.FS.readBinFile path
  let some s ← IO.ofExcept (pathNameSource b) | throw (IO.userError "missing source")
  let mut total := 0
  let source ← IO.mkRef (b,s)
  let begin ← IO.monoNanosNow
  for _ in [:4] do
    let (bytes,value) ← source.get
    let result ← IO.ofExcept (initialObjectsAt bytes value)
    total := total + result.1.length + result.2.length
  let finish ← IO.monoNanosNow
  IO.println s!"roster {path} count={total} {(finish-begin)/4} ns"

def singleton (file : String) : IO Unit := do
  let src ← IO.FS.readBinFile file
  let v ← IO.ofExcept (view src)
  let n := 131072
  for (label,bytes) in [("dense",ByteArray.mk (Array.replicate n 65)),
      ("alternating",ByteArray.mk ((Array.range n).map fun x => if x%2==0 then 66 else 0)),
      ("zero",ByteArray.mk (Array.replicate n 0))] do
    let layers : List LoadPages := [⟨⟨0,n⟩,0,⟨n,0⟩,true,true⟩]
    let specimen ← IO.mkRef bytes
    let mut total := 0
    let begin ← IO.monoNanosNow
    for i in [:6] do
      let start := i%2
      let input ← specimen.get
      let val ← IO.ofExcept (objectValues v input layers [⟨0,1,none,⟨start,n-start⟩⟩])
      total := total+val.length
    let finish ← IO.monoNanosNow
    IO.println s!"{label} {total} {(finish-begin)/6} ns"

def main (args : List String) : IO Unit := do
  singleton args[0]!
  for p in args do roster p
