import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.Elf.ClassView
def main (args : List String) : IO Unit := do
  let [original, output] := args | throw (IO.userError "expected original and candidate")
  let src ← IO.FS.readBinFile original
  let dst ← IO.FS.readBinFile output
  let demand ← IO.ofExcept (InitialLoadTail.fromImage src)
  let v ← IO.ofExcept (view dst)
  IO.println (repr (InitialLoadTail.retain demand v dst))
  IO.println (repr ((InitialLoadTail.placeWith true demand dst).map (· == dst)))
  for (mode, reads) in demand do
    let (ls, _) ← IO.ofExcept (InitialLoadTail.activation v dst mode)
    for (s, old) in reads do
      let actual ← IO.ofExcept (objectPayload v dst ls s)
      let changed := (List.range s.len).filter fun j =>
        let read (p : ObjectPayload) := ((p.2.get? (j/4096)).bind (·[j%4096]?)).getD 0
        read old != read actual
      let offsets ← changed.mapM fun j => IO.ofExcept (initialOffset ls dst.size (s.pos+j))
      IO.println (repr (s.pos,s.len,offsets))
