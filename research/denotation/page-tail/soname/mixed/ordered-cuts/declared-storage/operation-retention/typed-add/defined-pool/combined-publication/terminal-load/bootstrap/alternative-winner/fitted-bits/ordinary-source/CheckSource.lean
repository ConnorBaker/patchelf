import Acquire
import Operand
open Patchelf Elf ClassView CLI StoredNeeded
def main (args : List String) : IO Unit := do
  for src in args do
    let b ← IO.FS.readBinFile src
    let raw := if src.endsWith "separate" || src.endsWith "shared" then "abCdef".toUTF8 else "x".toUTF8
    for tag in [15,29] do
      for (label,read) in [("hint",site b 0),("empty",[]),("wrong",site b 1)] do
        match LicensedFitting.original b raw read tag with
        | .error e => IO.println s!"{src} {tag} {label} refused {e}"
        | .ok r =>
          let bytes := emit b r.words
          let a : FlagArgs := {values := [("--set-rpath",.inr raw)], flags := if tag==15 then ["--force-rpath"] else []}
          let opts : Options := {forceRpath := tag==15, consumers := [FileConsumer.retain "exit bit" EntryObservation.exitBit]}
          let actual := (fittedWithReads a opts b raw read).map fun p => p.val.1 == bytes
          IO.println s!"{src} {tag} {label} accepted stop={r.slot.stop} p={r.va} operand={r.operand} bit={r.bit} row={r.words.map (fun w => (w.1.pos,w.1.len))} structural={reprStr actual}"
