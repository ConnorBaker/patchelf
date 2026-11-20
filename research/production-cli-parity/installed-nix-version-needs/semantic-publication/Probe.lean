import SemanticPublish
open Patchelf Patchelf.Elf ClassView MappedPathSet CLI OriginalComparison.ForceCLI
def main (args : List String) : IO Unit := do
  let file :: text :: paths := args | throw (IO.userError "source requested-string [outputs...]")
  let src ← IO.FS.readBinFile file
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "source has no path roles")
  let profile := match checkedCommand src text "probe-out" "probe-source" true with
    | .ok _ => "original-only exact source qualified"
    | .error why => why
  IO.println s!"qualification: {profile}"
  for path in paths do
    let b ← IO.FS.readBinFile path
    match MappedPathSet.check src s text.toUTF8 true b with
    | .ok got => IO.println s!"{path}: checked={got == b} size={b.size}"
    | .error e => throw (IO.userError e)
