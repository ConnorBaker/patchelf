import Patchelf.Elf.MappedPathSet
open Patchelf Patchelf.Elf ClassView

def main (args : List String) : IO Unit := do
 for file in args do
  let src ← IO.FS.readBinFile file
  let t ← IO.monoMsNow
  match pathNameSource src with
  | .error e => IO.println s!"{file}: source refusal {e}"
  | .ok none => IO.println s!"{file}: outside profile"
  | .ok (some source) =>
   let elected := (← IO.monoMsNow)-t
   let t1 ← IO.monoMsNow
   let result := MappedPathSet.readOnlyObjectsAt src source
   let elapsed := (← IO.monoMsNow)-t1
   match result with
   | .error e => IO.println s!"{file}: object refusal {e}, {elapsed}ms"
   | .ok (linked,worlds) =>
    IO.println s!"{file}: {linked.length} objects, {linked.foldl (fun n r => n+(r.2.2.getD ByteArray.empty).size) 0} bytes, {worlds.length} worlds, source {elected}ms object {elapsed}ms"
