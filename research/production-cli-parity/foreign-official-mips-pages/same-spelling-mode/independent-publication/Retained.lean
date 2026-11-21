import Patchelf.CLI.Flags
open Patchelf Patchelf.CLI Patchelf.Elf ClassView

def roleRecords (a : ByteArray) := do
  let v ← view a
  v.worldValues a .both fun _ layers origins => origins.mapM fun origin => do
    let (_,rows) ← v.mappedDynamic a layers origin
    return (← v.observeRelocationRows a (some layers) rows (fun _ _ t _ => t.records.size)).toList

def main (args : List String) : IO Unit := do
  let [a,b] := args | throw (IO.userError "original and published provider required")
  let src ← IO.FS.readBinFile a
  let dst ← IO.FS.readBinFile b
  let x ← IO.ofExcept (roleRecords src)
  let y ← IO.ofExcept (roleRecords dst)
  IO.ofExcept (retainRuntimeRelocations src dst)
  IO.ofExcept (mipsModePublication src dst "$ORIGIN/libs".toUTF8 29)
  unless x == y && x.any (fun (_,rs) => rs.any (fun ns => ns.any (· > 0))) do
    throw (IO.userError "missing retained nonempty relocation table")
  IO.println s!"{x}"
