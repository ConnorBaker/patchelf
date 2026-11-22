import CleanValidity
import BackingControl
open Patchelf Elf Moved
def main (args : List String) : IO Unit := do
  if let ["--backing",file] := args then return ← CleanValidity.backingControl file
  let (out,paths) := match args with
    | "--save"::dir::files => (some (System.FilePath.mk dir),files)
    | files => (none,files)
  for path in paths do
    let b ← IO.FS.readBinFile path
    let raw := "$ORIGIN/../lib".toUTF8
    let e ← IO.ofExcept ((parse b).mapError reprStr)
    let actual ← IO.ofExcept (CLI.moveOrdinaryPool b e.elf raw)
    let r ← IO.ofExcept (qualify b raw)
    unless actual == r.clean do throw (IO.userError "ordinary move differs from selected cleanup")
    if let some dir := out then IO.FS.writeBinFile (dir / (System.FilePath.mk path).fileName.get!) actual
    IO.println s!"{path} native=Except.ok {actual.size}, matches selected cleanup"
    IO.println s!"validation={repr ((CleanValidity.closed r).map (fun _ => true))}"
    (← IO.getStdout).flush
