import Patchelf.CLI.Flags
open Patchelf Patchelf.CLI Patchelf.Elf ClassView MappedPathSet StoredNeeded

def offer (src : ByteArray) (i : Nat) : Except String ByteArray := do
  let e := (← (parse src).mapError parseErrorMessage).elf
  let a : FlagArgs := {values := [("--add-rpath",.inr "x".toUTF8)]}
  let opts : Options := {}
  let some (.perRole s arg named) := addPathRequest? a src e | throw "expected per-role election"
  let roles := s.linked.toList ++ s.worlds.flatMap Prod.snd
  let noDefs := fun (q : PathNameSource) => !q.view.sections.any (·.kind == 0x6ffffffd) &&
    !(q.linked.toList ++ q.worlds.flatMap Prod.snd).any (fun r => r.rows.any (fun row => verdefTag row.1))
  let append := fun refs => appendPathComponent ((ShrinkPath.occurrences refs Prod.fst Prod.snd).1.join.getD {}) arg
  let goals := (roles.map fun r => append r.strings).toArray
  let p ← prepare src s 29
  need (p.sites.all fun site => PathIndex.fits p.sites arg site.field i goals) "goal absent at offered index"
  let ws := PathIndex.words p.format (p.sites.toList.map fun site => (site,i)) ++ p.fixed
  need (decide (Licensed src ws p.reads)) "unlicensed offered index"
  let out := emit src ws
  retainRuntimeRelocations src out
  let (ready,_) ← pathOrNeededBytes a opts src out
  (validateBytes ready).mapError (fun err => err.message)
  let some t ← pathNameSource ready | throw "missing published ADD roles"
  need (noDefs t) "unexpected published version definitions"
  acceptMeaning src ready s t (mapStrings (fun refs => (observePathRole refs).retained ++ #[(29,some (append refs))]) s.meaning)
  let final := (← (parse ready).mapError parseErrorMessage).elf
  need ((← Run.dynStrings final .runpath) == [named] && (← Run.dynStrings final .rpath).isEmpty) "named ADD request differs"
  for tag in [DynTag.needed,.soname] do
    need ((← Run.dynStrings e tag) == (← Run.dynStrings final tag)) "changed named ADD dependency or SONAME"
  return ready

def main (args : List String) : IO UInt32 := do
  let [src,number,dest] := args | return 2
  let some i := number.toNat? | return 2
  let input ← IO.FS.readBinFile src
  match offer input i with
  | .error msg => IO.eprintln msg; return 1
  | .ok out =>
    let opts : Options := {outputPath := some dest}
    commitPrepared {values := [("--add-rpath",.inr "x".toUTF8),("--output",.inl dest)]} opts src input (out,none)
    return 0
