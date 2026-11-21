import JoinedObjects
open Patchelf Elf ClassView MappedPathSet PoolSource SingleSource
def main (args : List String) : IO Unit := do
  let [name] := args | throw (IO.userError "file")
  let src ← IO.FS.readBinFile name
  let a ← IO.monoMsNow
  let ⟨q,_⟩ ← IO.ofExcept (fromOriginal src "$ORIGIN/../lib".toUTF8 true)
  let b ← IO.monoMsNow
  let decl ← IO.ofExcept (pathObjects src q.s)
  let ⟨_⟩ ← IO.ofExcept (q.files decl)
  let c ← IO.monoMsNow
  let some (_,r::_) := q.s.worlds.head? | throw (IO.userError "roles")
  let val := q.objectsAt 0 0 decl r
  let result := val.isOk
  let e ← IO.monoMsNow
  IO.println s!"{name} original+names {b-a} declared+file {c-b} first role {e-c} ok={result}, declared={decl.length}"
