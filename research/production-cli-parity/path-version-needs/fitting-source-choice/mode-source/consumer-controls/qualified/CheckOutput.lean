import ModeOutcome
open Patchelf.Elf Patchelf.CLI OriginalComparison
def main (args : List String) : IO Unit := do
  let [input, run, forced] := args | throw (IO.userError "INPUT NORMAL FORCED")
  let src ← IO.FS.readBinFile input
  let parsed ← IO.ofExcept ((parse src).mapError reprStr)
  for (force, file) in [(false,run),(true,forced)] do
    let ⟨plan,_⟩ ← IO.ofExcept (checked {forceRpath := force} src "$ORIGIN/providers".toUTF8 parsed.elf)
    let expected ← IO.FS.readBinFile file
    let actual := StoredNeeded.emit src plan.words
    unless actual == expected do throw (IO.userError "emitted bytes differ")
    IO.println s!"force={force} exact={expected.size}"
