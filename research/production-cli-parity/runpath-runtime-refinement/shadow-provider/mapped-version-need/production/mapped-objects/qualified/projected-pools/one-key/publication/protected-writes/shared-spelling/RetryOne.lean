import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.CLI
def main (files : List String) : IO Unit := do
  for file in files do
    let src ← IO.FS.readBinFile file
    let first ← IO.FS.readBinFile (file ++ ".blocked")
    let target := file ++ ".published"
    let args : FlagArgs := {
      values := [("--output", .inl target)]
      replacements := [("libchoice.so".toUTF8,"other.so".toUTF8)] }
    let other := replacementAlternative args src
    let choice ← IO.ofExcept (other ())
    let decision ← IO.ofExcept (cachePublication src first other)
    unless decision == choice do throw (IO.userError "wrong selection")
    let blocked := (StoredNeeded.noRuntimeCache first.size).run first
    unless blocked.isOk == false do throw (IO.userError "first image lacked cache")
    IO.FS.writeBinFile target "existing".toUTF8
    publishPathOrNeeded args {outputPath := some target} file src first none other
    unless (← IO.FS.readBinFile target) == choice do throw (IO.userError "publication differs from choice")
    IO.println file
