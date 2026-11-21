import Package
open Patchelf.Elf ClassView RetagPackage PackageRpath

def main (argv : List String) : IO Unit := do
  let [variant,kind,input,output,ordinary] := argv | throw (IO.userError "expected case label, input and output")
  let src ← IO.FS.readBinFile input
  let out ← IO.FS.readBinFile output
  let wanted := "$ORIGIN".toUTF8
  let runtime ← IO.ofExcept (read src)
  let linked ← IO.ofExcept (linkedRead src)
  let mappedAfter ← IO.ofExcept (read out)
  let linkedAfter ← IO.ofExcept (linkedRead out)
  let row := fun name path => #[(1,name),(29,path)]
  let linkedName := if kind != "control" then "zibpkgdep.so" else "libpkgdep.so"
  let linkedPath := if kind == "path" then "$XRIGIN".toUTF8 else wanted
  unless runtime == row "libpkgdep.so".toUTF8 wanted && linked == row linkedName.toUTF8 linkedPath do
    throw (IO.userError "unexpected original role")
  unless mappedAfter == runtime.map promote && linkedAfter == linked.map promote &&
      SelectedPath.active mappedAfter == some (15,wanted) && SelectedPath.active linkedAfter == some (15,linkedPath) do
    throw (IO.userError "changed an observer's own retained references")
  let normal ← IO.FS.readBinFile ordinary
  let mappedNormal ← IO.ofExcept (read normal)
  let linkedNormal ← IO.ofExcept (linkedRead normal)
  unless mappedNormal == #[(1,"libpkgdep.so".toUTF8),(15,wanted)] &&
      linkedNormal == #[(1,linkedName.toUTF8),(15,wanted)] do throw (IO.userError "ordinary role differs")
  match Action.construct src wanted with
  | .ok accepted =>
    unless (kind == "control" || (variant == "separate" && kind == "split")) && accepted.val == out do throw (IO.userError "unexpected accepted bytes")
    IO.println "qualifier accepted; ordinary output equals construction"
  | .error why =>
    let expected := if variant == "baseline" && kind != "control" then some "linked and runtime names differ"
      else if variant == "separate" && kind == "path" then some "final original path occurrence has another spelling or is absent" else none
    unless some why == expected do throw (IO.userError why)
    IO.println why
