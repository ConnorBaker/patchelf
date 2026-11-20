import CacheModeQualified
open Patchelf.Elf ClassView
def main (args : List String) : IO Unit := do
  for file in args do
    let b ← IO.FS.readBinFile file
    let some s ← IO.ofExcept (pathNameSource b) | throw (IO.userError "source missing")
    let shape := s.worlds.map fun w => (w.1,w.2.map fun (r : PathNameRole) =>
      (r.uses.size,r.rows.filter (fun x => x.1 == 0x6ffffff0 || x.1 == 0x6ffffffe)))
    IO.println s!"{file} {repr shape} sections={(s.view.sections.filter (·.kind == 0x6ffffffe)).size}"
