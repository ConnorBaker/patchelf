import Patchelf.CLI.Flags
open Patchelf Elf ClassView

def needs (r : PathNameRole) := (r.rows.filter (·.1 == 1)).map Prod.snd

def main (xs : List String) : IO Unit := do
  for file in xs do
    let src ← IO.FS.readBinFile file
    let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "no roles")
    IO.println s!"{file}: linked {s.linked.map fun r => (r.extent.pos,needs r)}"
    for (p,rs) in s.worlds do
      let rows ← IO.ofExcept (rs.mapM fun r => do
        let origin ← s.view.runtimeOrigin (some r.layers) src r.extent.pos r.extent.len
        return (origin.pos,needs r))
      IO.println s!"{p} {rows}"
