import ActualCaller
open Patchelf Elf CLI ClassView FieldAssignments
def main (args : List String) : IO Unit := do
  let [file] := args | throw <| IO.userError "expected original"
  let bytes ← IO.FS.readBinFile file
  let e := (← IO.ofExcept ((parse bytes).mapError reprStr)).elf
  let a : FlagArgs := {values := [("--add-rpath",.inr "x".toUTF8)],files := #[file]}
  let some (.perRole s arg named) := addPathRequest? a bytes e | throw <| IO.userError "missing roles"
  let input ← IO.mkRef bytes
  for small in [false,true,true,false,false,true] do
    let start ← IO.monoNanosNow
    let mut sum := 0
    for _ in [:10] do
      let src ← input.get
      let out ← IO.ofExcept ((if small then ordinary else storedRoleAppend) a {} src e s arg named)
      sum := sum + out.size
    let stop ← IO.monoNanosNow
    IO.println s!"{file} {small} (10 producer calls): {stop-start} ns, checksum={sum}"
