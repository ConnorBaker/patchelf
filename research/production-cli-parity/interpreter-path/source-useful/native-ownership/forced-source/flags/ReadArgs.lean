import FlagStep
open Patchelf.CLI Patchelf.Research.TinyInterpreter
def main : IO UInt32 := do
  let xs := ["--set-interpreter","./jj","--page-size","16","--output","output.elf","input.elf"]
  let .files a ← parseFlagArgs xs {} true | return 1
  let b := normalArgs "output.elf"
  let ok := a.flags == b.flags && a.values == b.values && a.files == b.files &&
    a.renames == b.renames && a.replacements == b.replacements
  IO.println s!"all normalized arguments match {ok}"
  return if ok then 0 else 1
