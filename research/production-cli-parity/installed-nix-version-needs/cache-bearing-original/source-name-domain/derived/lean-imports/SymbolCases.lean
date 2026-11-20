import SymbolRights
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.Elf.NeededReplacement
open Patchelf.Research.ForceRole

private def bytes (xs : List UInt8) : ByteArray := ⟨xs.toArray⟩
private def verify (src : ByteArray) (table pool : Span) (pos : Nat) (new : UInt8) (ok : Bool) : IO Unit := do
  let f : Format := ⟨true,false⟩
  let ws : Words := [(⟨pos,1⟩,bytes [new])]
  let old := StoredRunpath.names f (table.bytes src) (pool.bytes src)
  let out := emit src ws
  let fresh := StoredRunpath.names f (table.bytes out) (pool.bytes out)
  let equal := (old.toOption == fresh.toOption)
  let admits := (RuntimePathStop.sourceNames f src ws table pool).isOk
  unless old.isOk && fresh.isOk && equal==ok && admits==ok do
    throw (IO.userError s!"index or character at {pos} -> {new}: unexpected admission {admits} or meaning {equal}")
  IO.println s!"sourceNames at {pos} -> {new}, complete ordinary symbol array equality {equal}, admission {admits}"

def main : IO Unit := do
  let rows := ((Array.replicate 80 (0 : UInt8)).set! 24 1).set! 48 2
  let src := ByteArray.mk rows ++ bytes [0,0,97,98,0,97,98,0]
  let table : Span := ⟨0,72⟩
  let pool : Span := ⟨80,8⟩
  verify src table pool 48 5 true
  verify src table pool 48 3 false
  verify src table pool 24 0 false
  verify src table pool 0 1 false
  verify src table pool 48 2 true
  verify src table pool 86 120 true
  verify src table pool 83 120 false
  verify src table pool 84 1 false
  let invalidTable := src.data.set! 48 99
  let broken := ByteArray.mk invalidTable
  let ws : Words := [(⟨86,1⟩,bytes [120])]
  let f : Format := ⟨true,false⟩
  unless (!(StoredRunpath.names f (table.bytes broken) (pool.bytes broken)).isOk &&
      (RuntimePathStop.sourceNames f broken ws table pool).isOk) do
    throw (IO.userError "same inaccessible nonzero symbol index was unexpectedly readable")
  IO.println "same invalid symbol index before and after passes equality fallback; original symbol array refuses"
