import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView MappedPathSet
def verify (src out : ByteArray) : Except String Unit := do
  let arg := "x".toUTF8
  let a : FlagArgs := {values := [("--add-rpath",.inr arg),("--output",.inl "dest")]}
  let opts : Options := {outputPath:=some "dest"}
  let before := (← (parse src).mapError parseErrorMessage).elf
  let some s ← pathNameSource src | throw "no source roles"
  let (ready,_) ← pathOrNeededBytes a opts src out
  need (ready == out) "preparation changed offered bytes"
  let append := fun (refs : PathStrings) =>
    appendPathComponent ((ShrinkPath.occurrences refs Prod.fst Prod.snd).1.join.getD {}) arg
  let named := appendPathComponent (((← Run.dynStrings before .runpath).getLast?).getD {}) arg
  checkAppendReady src ready before s append named

def main (args : List String) : IO UInt32 := do
  let [src,out] := args | return 2
  match verify (← IO.FS.readBinFile src) (← IO.FS.readBinFile out) with
  | .ok _ => IO.println "checkAppendReady ok"; return 0
  | .error e => IO.eprintln e; return 1
