import Patchelf.Elf.PathSymbolNames
import Patchelf.CLI.PathRows
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI

def readMeaning (path : String) : IO PathNameMeaning := do
  let some obs ← IO.ofExcept (pathNameRoles (← IO.FS.readBinFile path))
    | throw (IO.userError "outside the registered ELF profile")
  return obs

def sharing (path : String) : IO Bool := do
  let src ← IO.FS.readBinFile path
  let e := (← IO.ofExcept ((parse src).mapError (fun e => reprStr e))).elf
  let some rows := e.dynamic | throw (IO.userError "missing DYNAMIC")
  let some pool := e.dynstr | throw (IO.userError "missing dynstr")
  let some ix := finalTagIndex rows .runpath | throw (IO.userError "missing RUNPATH")
  let some row := rows[ix]? | throw (IO.userError "missing elected row")
  let off := row.value.toNat
  let some name := pool.lookup off | throw (IO.userError "bad RUNPATH")
  IO.ofExcept ((upstreamPathShared src e pool (off+name.size)).mapError CliError.message)

def main (args : List String) : IO Unit := do
  let [base] := args | throw (IO.userError "expected fixture directory")
  for pair in ["soname", "inactive"] do
    let readPair := fun (stem suffix : String) => do
      let left ← readMeaning (base ++ "/" ++ stem ++ pair ++ "-disjoint" ++ suffix)
      let right ← readMeaning (base ++ "/" ++ stem ++ pair ++ "-shared" ++ suffix)
      pure (left == right)
    unless ← readPair "" "" do throw (IO.userError "different source meanings")
    if ← sharing (base ++ "/" ++ pair ++ "-disjoint") then throw (IO.userError "unexpected sharing")
    unless ← sharing (base ++ "/" ++ pair ++ "-shared") do throw (IO.userError "expected sharing")
    for editor in ["cpp-", "lean-"] do
      for step in ["0", "1"] do
        if ← readPair editor step then throw (IO.userError "expected different output meanings")
    IO.println s!"{pair}: source meanings equal, both editors differ after each set"
