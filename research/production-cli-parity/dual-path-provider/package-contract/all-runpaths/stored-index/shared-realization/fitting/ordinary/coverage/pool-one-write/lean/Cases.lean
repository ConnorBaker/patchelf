import Single
open Patchelf Elf ClassView MappedPathSet
def main (args : List String) : IO Unit := do
  let [srcPath,dst,cleaned] := args | throw (IO.userError "SOURCE RAW CLEANED")
  let src ← IO.FS.readBinFile srcPath
  let some before ← IO.ofExcept (pathNameSource src) | throw (IO.userError "missing source roles")
  let raw := "$ORIGIN/../lib".toUTF8
  let result ← IO.ofExcept (Single.moveRawPool src before raw true)
  let _ ← IO.ofExcept (check src before raw true result)
  IO.FS.writeBinFile dst result
  let some after ← IO.ofExcept (pathNameSource result) | throw (IO.userError "missing result roles")
  let clean ← IO.ofExcept (cleanup src before result (moved := true))
  let _ ← IO.ofExcept (check src before raw true clean)
  IO.FS.writeBinFile cleaned clean
  IO.println s!"size={result.size} linked={after.linked.size} worlds={after.worlds.length} cleanupSupported={supported before true && supported after true}"
