import Compact
open Patchelf Elf CLI ClassView MappedPathSet
def main (args : List String) : IO Unit := do
  let [base, bad, dup] := args | throw (IO.userError "installed sample, truncated section link and duplicate original")
  let good ← IO.FS.readBinFile base
  let pe ← IO.ofExcept ((parse good).mapError reprStr)
  let reject := fun (label : String) (src raw : ByteArray) => do
    let o := storedMode? src raw pe.elf true
    let n := StoredCompact.storedMode src raw pe.elf true
    unless o.isNone && n.isNone do throw (IO.userError label)
    IO.println s!"{label}: both refuse"
  let noElf := ByteArray.empty
  let malformed ← IO.FS.readBinFile bad
  unless (pathNameSource noElf).toOption.any Option.isNone do throw (IO.userError "missing absent-role control")
  let .error msg := pathNameSource malformed | throw (IO.userError "missing role acquisition error")
  IO.println s!"bad linked section: {msg}"
  let request := "$ORIGIN/../lib".toUTF8
  reject "absent" noElf request
  reject "malformed" malformed request
  reject "counted" good (("$ORIGIN".toUTF8.push 0) ++ "hidden".toUTF8)
  reject "empty" good .empty
  let d ← IO.FS.readBinFile dup
  let p ← IO.ofExcept ((parse d).mapError reprStr)
  let some s ← IO.ofExcept (pathNameSource d) | throw (IO.userError "missing dual paths")
  let equal := "$ORIGIN/.".toUTF8
  let fitted := do
    let .bytes data ← (replaceMultiplePathsBytes {forceRpath := true} d p.elf equal).mapError reprStr
      | throw "missing ordinary byte candidate"
    return data
  let output ← IO.ofExcept (chooseSet d (some s) equal true fitted)
  let .error why := PathOccurrences.check d s equal true output | throw (IO.userError "expected differing occurrence meaning")
  unless PathOccurrences.multiple s && (validateBytes output).isOk && output.size == 143960
      && (storedMode? d equal p.elf true).isNone && (StoredCompact.storedMode d equal p.elf true).isNone do
    throw (IO.userError "duplicate ROLE control")
  IO.println s!"duplicate: checked and valid {output.size} bytes; both refuse: {why}"
