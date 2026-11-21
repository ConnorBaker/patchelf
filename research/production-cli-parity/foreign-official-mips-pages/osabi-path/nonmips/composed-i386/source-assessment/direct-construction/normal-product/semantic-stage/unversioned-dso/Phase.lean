import Qualified
open Patchelf Elf CLI ClassView I386Construction PoolAppend
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected original")
  let b ← IO.FS.readBinFile file
  let h ← IO.ofExcept (header b 3)
  let t := "$ORIGIN/libs".toUTF8
  let o ← IO.ofExcept (original h.staged t)
  let refs ← IO.ofExcept (o.v.dynamicStrings h.staged)
  let rt ← IO.ofExcept (runtimeStrings o.v h.staged)
  let oi ← IO.ofExcept (i386Imports b)
  let objects ← IO.ofExcept (i386PathObjects b)
  IO.println (refs.map Prod.fst,rt.map Prod.fst,oi.length,objects.length)
  match o.prepare 29 4096 with
  | .error e => IO.println e
  | .ok q =>
    let p := q.stage.model o
    let f ← IO.ofExcept p.enroll
    let g ← IO.ofExcept (p.geometry f.down)
    let rows := q.rows o
    let active ← IO.ofExcept (p.active f.down g rows)
    let _ ← IO.ofExcept (p.mappedPath f.down g rows active.down)
    IO.println (q.stage.delta,rows.map Prod.fst)
    match p.relocations f.down g rows active.down with
    | .error e => IO.println e
    | .ok _ => IO.println "retained"
