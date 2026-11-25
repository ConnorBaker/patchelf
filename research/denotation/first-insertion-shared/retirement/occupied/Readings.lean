import Editor.Dynamic

open Editor.Dynamic in
def main (args : List String) : IO Unit := do
  let [original, first, final] := args | throw (IO.userError "original first final")
  let old ← IO.FS.readBinFile original
  let path ← IO.FS.readBinFile first
  let flags ← IO.FS.readBinFile final
  let names ← IO.ofExcept (observe old)
  let operands ← IO.ofExcept (retainedOperands old)
  let r ← IO.ofExcept (prefixWords path)
  let s ← IO.ofExcept (prefixWords flags)
  let gotNames ← IO.ofExcept (observe path)
  let head ← IO.ofExcept (retainedOperands path 1)
  let tail ← IO.ofExcept (retainedOperands path 1 true)
  let goal := insertedNames false 29 ["$ORIGIN/private".toUTF8] names
  let last := insertedNames true 29 ["$ORIGIN/private".toUTF8] names
  IO.println s!"{gotNames == goal} {head == operands} {gotNames == last} {tail == operands} {s == flagWords r}"
