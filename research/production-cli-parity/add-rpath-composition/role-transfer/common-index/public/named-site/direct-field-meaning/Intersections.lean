import Direct
open Patchelf Elf CLI ClassView MappedPathSet StoredNeeded DirectField

def main (args : List String) : IO UInt32 := do
  let [file] := args | return 2
  let b ← IO.FS.readBinFile file
  let e := (← IO.ofExcept ((parse b).mapError reprStr)).elf
  let a : FlagArgs := {values := [("--add-rpath",.inr "x".toUTF8)], files := #[file]}
  let some (.perRole s arg named) := addPathRequest? a b e | return 3
  let roles := s.linked.toList ++ s.worlds.flatMap Prod.snd
  let goals := (roles.map (fun r => appendPathComponent ((ShrinkPath.occurrences r.strings Prod.fst Prod.snd).1.join.getD {}) arg)).toArray.push named
  let some ns := namedAppendIndex? e s.view.format | return 4
  let some role := s.linked[0]? | return 6
  let stop := role.extent.pos+role.rows.size*s.view.format.dynamic.size
  for (label,p) in [("original",← IO.ofExcept (prepare b s 29)),("direct",← IO.ofExcept (prepareDirect b s 29))] do
    let p := {p with sites:=p.sites.push ns}
    let value := ns.field.pos
    for (k,pr) in [("changed", {p with reads:=⟨value,1⟩::p.reads}),
        ("same", {p with reads:=⟨value+1,1⟩::p.reads}),
        ("stopTag", {p with fixed:=(⟨stop,1⟩,ByteArray.mk #[1])::p.fixed}),
        ("stopValue",{p with fixed:=(⟨stop+s.view.format.word,1⟩,ByteArray.mk #[231])::p.fixed})] do
      match storedFromPlan b arg pr goals with
      | .error why => IO.println s!"{label}/{k}: {why}"
      | .ok out =>
        let some t ← IO.ofExcept (pathNameSource out) | return 5
        let want := mapStrings (fun refs => (observePathRole refs).retained ++ #[(29,some (appendPathComponent ((ShrinkPath.occurrences refs Prod.fst Prod.snd).1.join.getD {}) arg))]) s.meaning
        let final := (← IO.ofExcept ((parse out).mapError reprStr)).elf
        IO.println s!"{label}/{k}: value={out[stop+s.view.format.word]?}, roles={normalize t.meaning==want}, wire={(validateBytes out).isOk}, named={(← IO.ofExcept (Run.dynStrings final .runpath)) == [named]}"
  return 0
