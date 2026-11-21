import JoinedObjects
open Patchelf Elf ClassView MappedPathSet PoolSource SingleSource
def main (args : List String) : IO Unit := do
  let [input, output] := args | throw (IO.userError "input and target")
  let src ← IO.FS.readBinFile input
  let dst ← IO.FS.readBinFile output
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "source unavailable")
  let decl ← IO.ofExcept (pathObjects src s)
  let some t ← IO.ofExcept (pathNameSource dst) | throw (IO.userError "target unavailable")
  let fresh ← IO.ofExcept (pathObjects dst t)
  let mut roles := 0
  let mut retained := true
  for ((_,rs),i) in s.worlds.zipIdx do
    for (r,j) in rs.zipIdx do
      let dyn ← IO.ofExcept (runtimeObjects src s r)
      let old ← IO.ofExcept (objectRead src i j decl dyn)
      let new ← IO.ofExcept (objectRead dst i j decl dyn)
      retained := retained && old == new
      roles := roles+1
  let before ← IO.ofExcept (initialObjects src)
  let after ← IO.ofExcept (initialObjects dst)
  IO.println s!"{output} worlds {s.worlds.length} roles {roles} declared {decl.length}/{fresh.length} supplied payloads equal {retained} fresh InitialObjectMeaning equal {before == after}"
