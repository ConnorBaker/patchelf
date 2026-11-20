import Patchelf.Elf.PathVersionNeeds
open Patchelf.Elf ClassView PathVersionNeeds

private def observe (src : ByteArray) : Except String (Nat × Nat) := do
  let some s ← pathNameSource src | throw "missing path source"
  let some (page, roles) := s.worlds.head? | throw "missing mapped page"
  let some r := roles.head? | throw "missing mapped role"
  unless r.uses.any (·.2.2 == 1) && !r.uses.any (·.2.2 == 1166) do
    throw "fixture relocation selection changed"
  let demands ← role src s.view r
  let imports ← roleImports src s.view r demands
  return (page, imports.size)

def main (args : List String) : IO Unit := do
  for file in args do
    match observe (← IO.FS.readBinFile file) with
    | .ok (page, count) => IO.println s!"ok {page} {count}"
    | .error e => IO.println s!"error {e}"

private def tableSensitive (table : Nat) : Except String (Option Nat × Import) :=
  if table = 0 then .ok (none, ⟨{}, 0, 0, false, .exact 0 none, none⟩)
  else .error "second table"

/- The cache elects the first occurrence of an ordinal. The second table's
callback would fail if evaluated. With no selected version index, definitions
are also unevaluated. -/
#guard (collect #[(0, 0, 1), (1, 0, 1)] (fun u => tableSensitive u.val.1)
    (fun _ => .error "definitions")).isOk

#guard !(collect #[(1, 0, 1), (0, 0, 1)] (fun u => tableSensitive u.val.1)
    (fun _ => .error "definitions")).isOk
