import Patchelf.CLI.Flags
open Patchelf Elf ClassView CLI
private def report (folder : System.FilePath) (label : String) (r : Except String ByteArray) : IO Unit := do
  match r with
  | .error why => IO.println s!"{label} error {why}"
  | .ok v => IO.FS.writeBinFile (folder / label) v; IO.println s!"{label} ok {v.size} validator={(validateBytes v).isOk}"

def main (args : List String) : IO Unit := do
  let [file,destination] := args | throw (IO.userError "SOURCE OUTPUT_DIRECTORY")
  let dir := System.FilePath.mk destination
  let src ← IO.FS.readBinFile file
  let raw := "$ORIGIN/new".toUTF8
  let some roles ← IO.ofExcept (pathNameSource src) | throw (IO.userError "missing roles")
  let shortened ← IO.ofExcept (MappedPathSet.shortened src roles raw false)
  let mid := (MappedPathSet.cleanup src roles shortened).toOption.getD shortened
  let check := PathOccurrences.check src roles raw false
  let repaired := PathOccurrences.repairVersion src roles raw false
  report dir "short" (.ok shortened)
  report dir "short-first" (check shortened)
  report dir "short-repair" (repaired shortened)
  report dir "clean-repair" (repaired mid)
  report dir "fast" (PathOccurrences.checkOrRepair src roles raw false shortened)
  report dir "first-error" (PathOccurrences.check src roles raw false ByteArray.empty)
  report dir "repair-error" (repaired ByteArray.empty)
  report dir "masked-error" (PathOccurrences.checkOrRepair src roles raw false ByteArray.empty)
  report dir "clear-missing" (PathVersionPlacement.clearVersions src ["absent".toUTF8])
  report dir "clear" (PathVersionPlacement.clearVersions src ["api".toUTF8])
  let .files a ← parseFlagArgs ["--set-rpath","$ORIGIN/new","--output",(dir/"issued").toString,file] {}
    | throw (IO.userError "expected path file")
  try flagFile a {outputPath:=some (dir/"issued")} ⟨file⟩; IO.println "normal ok"
  catch e => IO.println s!"normal error {e}"
