import StoredVersion
open Patchelf.Elf ClassView StoredNeeded VersionSupport
def main (args : List String) : IO Unit := do
  let [file,path] := args | throw (IO.userError "file path")
  let src ← IO.FS.readBinFile file
  let result ← IO.ofExcept (storedVersion src path.toUTF8 false)
  let (s,ws,m) := result.val
  let target := emit src ws
  let some reopened ← IO.ofExcept (pathNameSource target) | throw (IO.userError "fresh role absent")
  let after ← IO.ofExcept (PathVersionNeeds.atSource target reopened)
  IO.println s!"source useful actual stored success; changed={target != src}; parents={m.1.map List.length}; reopened={after == m}; check={repr (PathVersionNeeds.check src s target reopened)}"
