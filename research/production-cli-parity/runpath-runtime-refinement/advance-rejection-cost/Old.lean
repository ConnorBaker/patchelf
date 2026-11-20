import Before
open Patchelf.Elf.ClassView
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "source")
  let src ← IO.FS.readBinFile path
  let start ← IO.monoNanosNow
  let r := advanceLeadingPath src
  let msg := match r with
    | .ok out => s!"ok {out.size}"
    | .error why => why
  IO.println s!"{msg} elapsedNs={(← IO.monoNanosNow)-start}"
