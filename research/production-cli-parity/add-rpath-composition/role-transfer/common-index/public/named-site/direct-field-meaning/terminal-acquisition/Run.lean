import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView StoredNeeded MappedPathSet
def main (xs : List String) : IO UInt32 := do
  let [file,dest] := xs | return 2
  let src ← IO.FS.readBinFile file
  let stamp := fun (label : String) (x : Except String Nat) => IO.println s!"{label}={repr x}"
  let names ← pure (pathNameSource src)
  stamp "names" (names.map fun n => (n.map (·.linked.size)).getD 0)
  if let .ok (some s) := names then
    stamp "prepare" ((prepare src s 29 (keepInPlace:=true)).map (·.sites.size))
    let a : FlagArgs := {values:=[("--add-rpath",.inr "x".toUTF8),("--output",.inl dest)],files:=#[file]}
    let e := (← IO.ofExcept ((parse src).mapError reprStr)).elf
    if let some (.perRole _ arg named) := addPathRequest? a src e then
      stamp "ready" ((storedRoleAppend a {outputPath:=some ⟨dest⟩} src e s arg named).map ByteArray.size)
  return ← runFlags ["--add-rpath","x","--output",dest,file]
