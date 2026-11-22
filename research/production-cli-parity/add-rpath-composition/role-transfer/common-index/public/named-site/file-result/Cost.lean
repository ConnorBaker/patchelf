import FileResult
open Patchelf Elf CLI ClassView RoleAppend

/-- Include each call's actual reads, traversal, and candidate construction.
    For the ordinary runner the existing destination is replaced on each attempt. -/
def main (argv : List String) : IO Unit := do
  let [s,dest] := argv | throw (IO.userError "expected original and existing destination")
  let src ← IO.FS.readBinFile s
  let arg := "x".toUTF8
  let time (name : String) (read : Unit → IO Nat) := do
    let st ← IO.monoNanosNow
    let quantity ← read ()
    let elapsed := (← IO.monoNanosNow)-st
    if quantity != src.size then throw (IO.userError s!"{name}: unexpected size {quantity}")
    IO.println s!"{name} {elapsed}"
  for _ in [:3] do
    time "file" fun _ => do
      flagFile (args arg dest s) (options dest) ⟨s⟩
      return (← IO.FS.readBinFile dest).size
    time "offer" fun _ => do
      let ⟨out,_⟩ ← IO.ofExcept (offer src arg dest s)
      return out.size
    time "publication" fun _ => do
      let ⟨out,_⟩ ← IO.ofExcept (publication src arg dest s)
      return out.size
  let ⟨out,q,t,after,effect,same⟩ ← IO.ofExcept (fresh src arg)
  for _ in [:3] do
    time "original allocation and per-role read proof" fun _ => do
      let ⟨b,_⟩ ← IO.ofExcept (fromOriginal (← IO.FS.readBinFile s) arg)
      return b.size
    time "allocation and fresh target election" fun _ => do
      let ⟨b,_⟩ ← IO.ofExcept (fresh (← IO.FS.readBinFile s) arg)
      return b.size
    time "typed named validation given receipt" fun _ => do
      let _ ← IO.ofExcept (typedNames src q)
      return out.size
    time "retained resources given receipt and selectors" fun _ => do
      let _ ← IO.ofExcept (retained q t after effect same)
      return out.size
