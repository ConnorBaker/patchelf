import Lean.Data.Json
import Patchelf.CLI
import Patchelf.Elf.MappedPathSet

open Patchelf Elf ClassView Lean

private def result (x : Except String α) (render : α → Json) : Json :=
  match x with
  | .ok a => render a
  | .error why => Json.mkObj [("error", toJson why)]

private def names (r : PathNameRole) := r.strings.toList.map fun (tag, txt) =>
  (tag, txt.bind String.fromUTF8?)

def main (files : List String) : IO UInt32 := do
  for file in files do
    let b ← IO.FS.readBinFile file
    let v ← IO.ofExcept (view b)
    let worlds ← IO.ofExcept (activeWorlds v (fun i => v.format.field b v.format.program (v.phBase i)) .both)
    let mut readings : List Json := []
    for (page, readers) in worlds do
      for (ls, o) in readers do
        let some d := (v.dynamicExtents b o)[0]? | return 1
        let get := fun p n => result (v.runtimeOrigin (some ls) b (d.pos+p) n) (fun s => toJson s.pos)
        let rows := result (v.activeRuntimeRows b d.pos d.len (some ls)) (fun rs => toJson rs.size)
        let cell := result (v.runtimeBytes (some ls) b (d.pos+192) 16) (fun x => toJson x.size)
        readings := Json.mkObj [("page", toJson page), ("rows", rows), ("cellBytes", cell),
          ("tagOrigin", get 192 8), ("valueOrigin", get 200 8), ("cellOrigin", get 192 16)] :: readings
    let parsed ← IO.ofExcept ((parse b).mapError reprStr)
    let named := result (CLI.Run.dynStrings parsed.elf .runpath) (fun xs => toJson (xs.map String.fromUTF8?))
    let elected := pathNameSource b
    let strings := result elected fun s => match s with
      | none => Json.null
      | some s => Json.mkObj [("linked", toJson (s.linked.toList.map names)),
          ("mapped", toJson ((s.worlds.flatMap fun w => w.2.map names).eraseDups))]
    let prepared := result (do
      let some s ← elected | throw "no roles"
      MappedPathSet.prepare b s 29 (keepInPlace:=true)) (fun _ => toJson "ok")
    IO.println (Json.mkObj [("readings", toJson readings.reverse),
      ("strings", strings), ("named", named), ("prepare", prepared)]).compress
  return 0
