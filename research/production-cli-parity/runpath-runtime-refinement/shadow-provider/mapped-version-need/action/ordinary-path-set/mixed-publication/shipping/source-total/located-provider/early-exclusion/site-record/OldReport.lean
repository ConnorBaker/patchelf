import Patchelf.Elf.MixedPathSpelling
open Patchelf.Elf ClassView StoredNeeded NeededReplacement MappedRequirements
def main (files : List String) : IO Unit := do
  for name in files do
    let bs ← IO.FS.readBinFile name
    let .ok (some s) := elect bs | throw (IO.userError name)
    let pairs := [("libchoice.so".toUTF8,"VER_2".toUTF8)]
    let .ok m := occurrenceMaterials bs pairs s | throw (IO.userError "materials")
    let entries := ((m.sites.zip m.goals).zip m.poolOrigins).map fun ((r,g),o) => (r,g,o)
    for (site, goal, origin) in entries do
      let area := match origin with
        | .inl span => Except.ok span
        | .inr va => s.view.runtimeOrigin (some s.layers) bs va.pos va.len
      let .ok w := area | throw (IO.userError "origin")
      let o := match origin with | .inl _ => "file" | .inr _ => "virtual"
      IO.println s!"{name} {site.field.pos} {site.old} {goal.data.toList} {o} {w.pos}/{w.len} {site.pool.bytes == w.bytes bs}"
    match occurrencePlan bs pairs s with
    | .error msg => IO.println s!"{name}: error {msg}"
    | .ok ws => IO.println s!"{name}: {ws.map (fun (w,v) => (w.pos,w.len,v.data.toList))}"
