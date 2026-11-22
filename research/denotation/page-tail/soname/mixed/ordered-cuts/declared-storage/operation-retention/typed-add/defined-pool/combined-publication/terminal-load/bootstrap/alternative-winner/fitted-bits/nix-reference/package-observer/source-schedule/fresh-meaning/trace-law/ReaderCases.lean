import RoleElection
open Patchelf.Elf ClassView
private def role (r : PathNameRole) :=
  (r.phtOrigin, r.rows.toList, r.strings.toList.map (fun kv => (kv.1, kv.2.map (fun b : ByteArray => b.data.toList))),r.symbols.size)
def main (files : List String) : IO Unit := do
  for file in files do
    match pathNameSource (← IO.FS.readBinFile file) with
    | .error e => IO.println s!"error {e}"
    | .ok none => IO.println "unrecognized"
    | .ok (some s) => IO.println s!"roles {repr (s.linked.toList.map role, s.worlds.map fun (pg,rs) => (pg, rs.map role))}"
