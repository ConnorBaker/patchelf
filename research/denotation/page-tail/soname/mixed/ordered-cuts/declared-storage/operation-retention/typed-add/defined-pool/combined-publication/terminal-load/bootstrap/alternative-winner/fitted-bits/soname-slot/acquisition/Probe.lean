import Patchelf.Elf.MappedPathSet
open Patchelf.Elf Patchelf.Elf.ClassView MappedPathSet
def main (args : List String) : IO UInt32 := do
  let [mode,file] := args | return 2
  let src ← IO.FS.readBinFile file
  let some s ← IO.ofExcept (pathNameSource src) | return 3
  if mode == "meaning" then IO.println (reprStr s.meaning); return 0
  if mode == "capacity" then
    let raw := ByteArray.mk (Array.replicate 128 65)
    for result in [((spellingPlan src s raw false).map fun _ => ()),(rawSpelling src s raw false).map fun _ => ()] do
      match result with
      | .ok _ => IO.println "ok"
      | .error msg => IO.println msg
    return 0
  let pool ← IO.ofExcept (s.view.section src ".dynstr")
  let some r := s.linked[0]? | return 4
  let some (_,i) := r.rows.find? (fun r => pathTag r.1) | return 4
  let some old := (StringTable.mk r.pool).lookup i | return 5
  match versionSlotFrom src pool.file i old "x".toUTF8 with
  | .ok slot => IO.println s!"slot={slot.val.stop}"; return 0
  | .error error => IO.println error; return 1
