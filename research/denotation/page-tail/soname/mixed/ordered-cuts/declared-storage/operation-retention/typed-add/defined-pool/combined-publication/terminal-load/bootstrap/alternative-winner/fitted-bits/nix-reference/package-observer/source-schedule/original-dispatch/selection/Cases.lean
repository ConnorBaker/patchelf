import SelectedPackage
open Patchelf Elf ClassView MappedPathSet StoredNeeded CLI OriginalSelection StoredPreflight
private def runCase (file dest : String) : IO Unit := do
  let txt := "sampled".toUTF8
  let src ← IO.FS.readBinFile file
  let opts : Options := {outputPath := some dest, consumers := [care]}
  let args := packageArgs txt dest file
  let argv := ["--no-clobber-old-sections","--set-rpath","sampled","--output",dest,file]
  let .files parsed ← parseFlagArgs argv {} | throw (IO.userError "expected files")
  unless parsed.flags == args.flags && parsed.values == args.values && parsed.files == args.files &&
    parsed.replacements == args.replacements && parsed.renames == args.renames do throw (IO.userError "parser fields differ")
  let derived ← match selected src txt dest file opts rfl rfl with
    | .error err => do IO.println s!"qualifier: {err}"; pure none
    | .ok witness => do
      let out := emit src witness.words
      IO.println s!"qualifier: {witness.words.length} words, {out.size} bytes"
      pure (some out)
  IO.FS.writeBinFile dest "before".toUTF8
  let rc ← runFlags argv false (fun _ => [care]) (fun _ => some storedOnly)
  let real ← IO.FS.readBinFile dest
  if let some out := derived then
    unless rc == 0 && real == out do throw (IO.userError "derived bytes differ from actual command")
  IO.println s!"runFlags {rc}; size {real.size}; original {real == src}; sentinel {real == "before".toUTF8}"
#eval show IO Unit from do
  let root := (← IO.getEnv "SELECTION_FIXTURE").get!
  runCase root (root++".out")
