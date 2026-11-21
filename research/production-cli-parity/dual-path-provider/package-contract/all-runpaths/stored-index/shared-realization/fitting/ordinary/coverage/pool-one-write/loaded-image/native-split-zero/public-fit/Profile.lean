import Patchelf.Elf.MappedPathSet

open Patchelf.Elf ClassView MappedPathSet

def main (args : List String) : IO Unit := do
  for name in args do
    let src ← IO.FS.readBinFile name
    let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "no elected roles")
    let roles := s.linked.toList ++ s.worlds.flatMap (·.2)
    IO.println s!"{name}: supported={supported s} bounded={bounded s}"
    for r in roles do
      let rootCount := r.rows.filter fun (tag,_) => tag == 0x6ffffffe
      IO.println s!"  pool={r.pool.size} names={((roleNames s r true).length)} verneed={rootCount.size}"
