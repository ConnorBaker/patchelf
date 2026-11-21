import BootstrapPath
open Patchelf.Elf ClassView StoredNeeded StoredRunpath

def report (src : ByteArray) (bootstrap : Span) : Except String String := do
  let ((v,ph,_),_) ← (tables src.size).run src
  let i ← uniqueIndex v.segments (·.kind == 2) "runtime DYNAMIC"
  let phArea ← v.backingWith src.size ph (ph i .address) (ph i .fileSize)
  let describe := fun (a : Span) => do
    let rows ← PrintPath.runtimeRows src v.format a
    let tags := rows.filter fun r => pathTag r.1
    return s!"{a.pos}:{reprStr tags}"
  let some printed ← PrintPath.read src | throw "no print result"
  return s!"{← describe phArea}|{← describe bootstrap}|{String.fromUTF8? printed}"

def main (args : List String) : IO Unit := do
  let [file,pos,len] := args | throw (IO.userError "FILE BOOTSTRAP_OFFSET BOUND")
  let some p := pos.toNat? | throw (IO.userError "offset")
  let some n := len.toNat? | throw (IO.userError "bound")
  IO.println (← IO.ofExcept (report (← IO.FS.readBinFile file) ⟨p,n⟩))
