import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView
def main (argv : List String) : IO Unit := do
  let [file,dest,arg] := argv | throw (IO.userError "expected original, published, component")
  let src ← IO.FS.readBinFile file
  let out ← IO.FS.readBinFile dest
  let e := (← IO.ofExcept ((parse src).mapError parseErrorMessage)).elf
  let t := (← IO.ofExcept ((parse out).mapError parseErrorMessage)).elf
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "missing original roles")
  let .files a ← parseFlagArgs ["--add-rpath",arg,"--output",dest,file] {} | throw (IO.userError "expected ADD")
  let some (.uniform set) := addPathRequest? a src e | throw (IO.userError "expected uniform append")
  let some spelling := set.pathValue "--set-rpath" | throw (IO.userError "missing derived spelling")
  IO.println (repr (checkAppendReady src out e s (fun _ => spelling) spelling,
    (requirePathPool out t).isOk,
    (t.phdrs.filter (·.type == .PT_DYNAMIC)).map (fun ph => programReadRole out t ph == .dynamic)))
