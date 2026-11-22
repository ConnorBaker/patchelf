import Repair
import Patchelf.CLI.Flags
open Patchelf Elf ClassView CLI
def main (args : List String) : IO Unit := do
  if let ["--emit",srcFile,proposed,destination] := args then
    let src ← IO.FS.readBinFile srcFile
    let b ← IO.FS.readBinFile proposed
    let repaired ← IO.ofExcept (Reached.repair src b)
    IO.FS.writeBinFile destination repaired.val
    return
  let srcFile :: rest := args | throw (IO.userError "SOURCE OUTPUT...")
  let src ← IO.FS.readBinFile srcFile
  for file in rest do
    let b ← IO.FS.readBinFile file
    let observed := fun mode => (Reached.observe b mode).toOption
    let whereAt := fun mode => (Reached.site b mode).toOption
    let verb := if file.endsWith "add" || file.endsWith "add-fixed" || file.endsWith "add-raw" ||
                   file.endsWith "add-naive" || file.endsWith "add-needed" then "--add-needed" else "--set-rpath"
    let a : FlagArgs := {values := [(verb,.inr "$ORIGIN/../lib/long-directory-name".toUTF8)]}
    let pub := (pathOrNeededBytes a {} src b).map fun (out,_) => out==b
    let objects := MappedPathSet.retainChanged src b
    let result := (Reached.repair src b).map fun out => out.val == b
    IO.println s!"{file} main={repr (observed .linuxMain)} opened={repr (observed .glibcOpened)} sites={repr (whereAt .linuxMain)},{repr (whereAt .glibcOpened)} retained={repr objects} prepared={repr pub} repairIdentity={repr result}"
