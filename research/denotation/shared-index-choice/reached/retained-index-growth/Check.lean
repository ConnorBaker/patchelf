import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView MappedPathSet
def verify (src out : ByteArray) : Except String (Nat × Nat × Nat) := do
  let arg := "x".toUTF8
  let a : FlagArgs := {values := [("--add-rpath",.inr arg),("--output",.inl "dest")]}
  let opts : Options := {outputPath:=some "dest"}
  let before := (← (parse src).mapError parseErrorMessage).elf
  let some s ← pathNameSource src | throw "no source roles"
  let (ready,_) ← pathOrNeededBytes a opts src out
  need (ready == out) "preparation changed offered bytes"
  let some t ← pathNameSource ready | throw "no returned roles"
  let append := fun (refs : PathStrings) =>
    appendPathComponent ((ShrinkPath.occurrences refs Prod.fst Prod.snd).1.join.getD {}) arg
  let named := appendPathComponent (((← Run.dynStrings before .runpath).getLast?).getD {}) arg
  (validateBytes ready).mapError (fun err => err.message)
  acceptMeaning src ready s t (mapStrings (fun refs => (observePathRole refs).retained ++ #[(29,some (append refs))]) s.meaning)
  let e := (← (parse ready).mapError parseErrorMessage).elf
  need ((← Run.dynStrings e .runpath) == [named] && (← Run.dynStrings e .rpath).isEmpty) "named ADD request differs"
  for tag in [DynTag.needed,.soname] do
    need ((← Run.dynStrings before tag) == (← Run.dynStrings e tag)) "changed named ADD dependency or SONAME"
  return (s.linked.toList.length,t.worlds.length,(t.worlds.flatMap Prod.snd).length)

def main (args : List String) : IO UInt32 := do
  let [src,out] := args | return 2
  match verify (← IO.FS.readBinFile src) (← IO.FS.readBinFile out) with
  | .ok v => IO.println (repr v); return 0
  | .error e => IO.eprintln e; return 1
