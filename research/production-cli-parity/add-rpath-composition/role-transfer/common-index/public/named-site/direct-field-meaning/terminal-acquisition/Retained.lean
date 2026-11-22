import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView MappedPathSet StoredNeeded
def main (xs : List String) : IO UInt32 := do
  let [file] := xs | return 2
  let src ← IO.FS.readBinFile file
  let a : FlagArgs := {values:=[("--add-rpath",.inr "x".toUTF8)],files:=#[file]}
  let e := (← IO.ofExcept ((parse src).mapError reprStr)).elf
  let some (.perRole s arg named) := addPathRequest? a src e | return 3
  let some r := s.linked[0]? | return 4
  let some site := namedAppendIndex? e s.view.format | return 5
  let f := s.view.format
  let offset := r.rows.size*f.dynamic.size
  let area : Span := ⟨r.extent.pos+offset,f.word⟩
  let p ← IO.ofExcept (prepare src s 29 (keepInPlace:=true))
  let p := {p with sites:=p.sites.push site}
  let roles := s.linked.toList ++ s.worlds.flatMap Prod.snd
  let goals := (roles.map fun q => appendPathComponent ((ShrinkPath.occurrences q.strings Prod.fst Prod.snd).1.join.getD {}) arg).toArray.push named
  let origins : List Span ← IO.ofExcept <| (s.worlds.flatMap Prod.snd).mapM fun q =>
    s.view.runtimeOrigin (some q.layers) src (q.extent.pos+offset+f.word) f.word
  let vals : List Nat := ((area.pos+f.word) :: origins.map Span.pos).eraseDups
  IO.println s!"stopTag={area.pos}, linked and mapped values={vals}"
  let writes : Words := vals.zipIdx.map fun (pos,i) => (⟨pos,1⟩,ByteArray.mk #[UInt8.ofNat (231+i)])
  let val := site.field.pos
  let seek := fun (label : String) (plan : Plan) => do
    match storedFromPlan src arg plan goals with
    | .error why => IO.println s!"{label}: {why}"
    | .ok out =>
      let some t ← IO.ofExcept (pathNameSource out) | throw (IO.userError "no fresh roles")
      let expected := mapStrings (fun refs => (observePathRole refs).retained ++ #[(29,some (appendPathComponent ((ShrinkPath.occurrences refs Prod.fst Prod.snd).1.join.getD {}) arg))]) s.meaning
      let final := (← IO.ofExcept ((parse out).mapError reprStr)).elf
      IO.println s!"{label}: values={vals.map (out[·]?)}, roles={normalize t.meaning==expected}, wire={(validateBytes out).isOk}, named={(← IO.ofExcept (Run.dynStrings final .runpath)) == [named]}"
  seek "unused values" {p with fixed := writes++p.fixed}
  seek "retained value" {p with fixed := writes++p.fixed, reads := origins ++ p.reads}
  seek "tag" {p with fixed := (⟨area.pos,1⟩,ByteArray.mk #[1])::p.fixed}
  seek "changed original byte" {p with reads := ⟨val,1⟩::p.reads}
  seek "equal original byte" {p with reads := ⟨val+1,1⟩::p.reads}
  return 0
