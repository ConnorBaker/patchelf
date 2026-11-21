import Patchelf.Main
open Patchelf Elf CLI
def publishTrial : IO Unit := do
  let src ← IO.FS.readBinFile "../pkg/one"
  let good ← IO.FS.readBinFile "../default-a"
  let dst : System.FilePath := "../probe-published"
  let opts : Options := {outputPath := some dst}
  let a : FlagArgs := {
    values := [("--set-rpath",.inr "$ORIGIN/a".toUTF8),("--output",.inl dst.toString)]
    replacements := [("libchoice.so".toUTF8,"VER_2".toUTF8)]}
  for (test,b) in [("normal",good),("changed",good.set! 0x55e3 (good[0x55e3]! ^^^ 128))] do
    let initial := "sentinel".toUTF8
    IO.FS.writeBinFile dst initial
    let status ← try
      publishPathOrNeeded a opts "../pkg/one" src b
      pure "ok"
    catch e => pure e.toString
    let value ← IO.FS.readBinFile dst
    IO.println s!"{test} status={status}, wrote-candidate={value==b}, retained-destination={value==initial}"
#eval publishTrial
