import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView

def main (argv : List String) : IO Unit := do
  let [file, text] := argv | throw (IO.userError "expected source and component")
  let input ← IO.FS.readBinFile file
  let (FlagCommand.files a) ← parseFlagArgs ["--add-rpath",text,"--output","dest",file] {}
    | throw (IO.userError "expected file request")
  let e := (← IO.ofExcept ((parse input).mapError parseErrorMessage)).elf
  let some s ← IO.ofExcept (pathNameSource input) | throw (IO.userError "missing path source")
  let kind := match addPathRequest? a input e with
    | some (.perRole ..) => "perRole"
    | some (.uniform _) => "uniform"
    | none => "absent"
  IO.println (repr (kind, appendNoDefs s, (namedAppendIndex? e s.view.format).isSome, (coupledAdd? a input).isSome))
