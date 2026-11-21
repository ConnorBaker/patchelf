import Exact
open Patchelf Elf ClassView StoredNeeded

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected original ELF")
  let elf ← IO.FS.readBinFile path
  let mut accepted := 0
  let mut refused := 0
  for clip in [0, 15, 16, 51, 52, 307, 348, 349, 1024, 7327, 7328] do
    let src := elf.extract 0 clip
    for extent in [0, 52, 7327, 7328, 7329] do
      let before := (Baseline.noRuntimeCache extent).run src
      let after := (noRuntimeCache extent).readWith (fun span => span.bytes src)
      unless reprStr before == reprStr after do
        throw (IO.userError s!"cache observation differs at length {clip} and extent {extent}")
      if after.isOk then accepted := accepted + 1 else refused := refused + 1
  unless accepted == 4 && refused == 51 do
    throw (IO.userError s!"unexpected cache results: {accepted} accepted, {refused} refused")
