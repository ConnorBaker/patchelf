import Patchelf.CLI.Flags
open Patchelf Patchelf.Elf Patchelf.CLI
def project (rs : List (Array (ClassView.RelocationTable × Bool) × (Unit → Except String (I386Startup × I386Uses)))) : Except String (List (I386Startup × I386Uses)) := rs.mapM fun x => x.2 ()
def main (args : List String) : IO Unit := do
  for p in args do
    let b ← IO.FS.readBinFile p
    let mild := i386Wire b false
    let full := i386Wire b true
    let old := ClassView.relocationViews b ClassView.View.i386ProgramRoles fun f addr t _ =>
      (t, t.records.isEmpty || addr % f.word == 0)
    match full, mild, old with
    | .ok rows, .ok skip, .ok (_,raw) =>
      let phys := rows.map Prod.fst
      let desc := phys.map fun role => role.toList.map fun (t,align) =>
        (t.role,t.kind,t.records.size,t.relativeAddends.toList,align)
      IO.println (p,phys == raw,(project rows).toOption == (project skip).toOption,reprStr desc)
    | .error why, _, .ok (_,raw) => IO.println (p,why,reprStr (raw.map Array.size))
    | .error err, .ok skip, _ => IO.println (p,err,(project skip).isOk)
    | _,_,_ => IO.println s!"{p}: refused"
