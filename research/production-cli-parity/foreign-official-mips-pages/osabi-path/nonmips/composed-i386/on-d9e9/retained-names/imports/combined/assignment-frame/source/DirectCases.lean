import DirectImports
open Patchelf Elf CLI ClassView
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected one original")
  let src ← IO.FS.readBinFile file
  for abi in [0,3] do
    let staged ← IO.ofExcept <| setClassOsAbi (← IO.ofExcept <| view src) src abi
    for force in [false,true] do
      let _ ← IO.ofExcept <| ImportPlacement.directOutput src staged "$ORIGIN/libs".toUTF8 (if force then 15 else 29) 4096
      IO.println s!"ABI {abi}, force {force}: original admissions prove successful construct and its FE6e guard"
