import FromOriginalObjects
open Patchelf Elf ClassView MappedPathSet PoolSource SingleSource
def main (args : List String) : IO Unit := do
  let [f] := args | throw (IO.userError "ELF input")
  let b ← IO.FS.readBinFile f
  match allInitialObjects b "$ORIGIN/../lib".toUTF8 true with
  | .ok c =>
    unless f != "ordered-equal" do throw (IO.userError "accepted a changed object")
    let actual ← IO.ofExcept (Single.moveRawPool b c.val.s "$ORIGIN/../lib".toUTF8 true)
    unless actual == image c.val.p b do throw (IO.userError "incorrect actual candidate")
    unless (← IO.ofExcept (initialObjects b)) == (← IO.ofExcept (initialObjects actual)) do
      throw (IO.userError "fresh object comparison disagrees")
    IO.println s!"{f}: source qualifies, actual complete candidate and independently re-elected objects agree"
  | .error e =>
    unless f == "ordered-equal" && e == "assigned object bytes change" do throw (IO.userError e)
    IO.println s!"{f}: {e}"
