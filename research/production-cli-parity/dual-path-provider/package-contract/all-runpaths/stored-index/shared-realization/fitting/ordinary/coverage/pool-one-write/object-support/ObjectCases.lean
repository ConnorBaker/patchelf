import RosterJoin
open Patchelf Elf ClassView MappedPathSet PoolSource SingleSource
def main (args : List String) : IO Unit := do
  let [input] := args | throw (IO.userError "expected input")
  let src ← IO.FS.readBinFile input
  let text := "$ORIGIN/../lib".toUTF8
  let res := fromOriginalWithRosters src text true
  match res with
  | .error e =>
    IO.println s!"source refusal: {e}"
    unless input == "ordered-equal" && e == "retained object support or elected contents changed" do
      throw (IO.userError "unexpected source refusal")
  | .ok c =>
    unless input != "ordered-equal" do throw (IO.userError "unexpected source acceptance")
    let out := image c.val.p src
    unless (← IO.FS.readBinFile (input++".reference")) == out do throw (IO.userError "wrong complete candidate")
    let old ← IO.ofExcept (initialObjects src)
    let current ← IO.ofExcept (initialObjects out)
    unless old == current do throw (IO.userError "fresh entire object meanings disagree")
    IO.println s!"accepted {c.val.s.worlds.length} worlds, all reference bytes and independently re-elected full object meanings agree"
