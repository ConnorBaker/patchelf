import Patchelf.Elf.RuntimePathStop
open Patchelf.Elf Patchelf.Elf.ClassView

def reopened (input output : ByteArray) : Except String (Nat × Nat × Nat) := do
  let before ← RuntimePathStop.read input
  let after ← RuntimePathStop.read output
  let kept := before.rows.filter DynamicRows.retained
  unless kept == after.rows && before.linkedRefs == after.linkedRefs &&
      before.runtimeRefs == after.runtimeRefs do
    throw "reopened row or string observation differs"
  unless (← osPathPayloads input) == (← osPathPayloads output) do
    throw "original OS payload differs"
  unless (← RuntimePathStop.remove input) == output && (← RuntimePathStop.remove output) == output do
    throw "actual public file differs from computation or reopened removal"
  return (before.rows.length, after.rows.length, before.runtimeRefs.size)

def main (args : List String) : IO Unit := do
  let a :: b :: rest := args | return
  let evidence ← IO.ofExcept (reopened (← IO.FS.readBinFile a) (← IO.FS.readBinFile b))
  IO.println s!"{b}\t{evidence}"
  main rest
