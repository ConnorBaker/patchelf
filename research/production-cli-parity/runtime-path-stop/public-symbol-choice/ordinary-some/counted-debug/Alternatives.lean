import Patchelf.CLI.Flags
import Patchelf.CLI.PathOccurrences
open Patchelf Patchelf.Elf ClassView
def main (args : List String) : IO Unit := do
  let [srcFile,rawFile,outFile,mode] := args | throw (IO.userError "expected four arguments")
  let src ← IO.FS.readBinFile srcFile
  let raw ← IO.FS.readBinFile rawFile
  let out ← IO.FS.readBinFile outFile
  let some source ← IO.ofExcept (pathNameSource src) | throw (IO.userError "missing source role")
  let force := mode == "force"
  let showStage := fun (label : String) (candidate : Except String ByteArray) => do
    match candidate with
    | .error msg => IO.println s!"{label} error {msg}"
    | .ok bytes => do
      IO.FS.writeBinFile (outFile ++ "." ++ label ++ ".so") bytes
      IO.println s!"{label} equals-public {bytes==out} checked {(MappedPathSet.checkRaw src source raw force bytes).isOk}"
  showStage "source" (.ok src)
  showStage "ordinary" (ClassView.setClassPath src raw force none 4096 false)
  showStage "stored" (MappedPathSet.rawSpelling src source raw force)
  showStage "move" (MappedPathSet.moveRawPool src source raw force)
  let opts : Patchelf.CLI.Options := {forceRpath := force}
  let args : Patchelf.CLI.FlagArgs := {values := [("--set-rpath",.inr raw)]}
  try
    let bytes ← Patchelf.CLI.ordinaryPathOutput args opts src true
    showStage "complete-ordinary" (.ok bytes)
  catch e => IO.println s!"complete-ordinary error {e}"
