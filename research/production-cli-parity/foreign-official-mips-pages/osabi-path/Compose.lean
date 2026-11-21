import Patchelf.CLI.Flags
open Patchelf Patchelf.CLI Patchelf.Elf
def main (args : List String) : IO Unit := do
  let base ← IO.FS.readBinFile args[0]!
  let dest := System.FilePath.mk args[1]!
  let text := "/nonexistent".toUTF8
  for (old,name) in [(0,"linux"),(3,"sysv"),(9,"sysv"),(127,"linux"),(0,"freebsd"),(0,"unknown-abi")] do
    let src := base.set! 7 old.toUInt8
    let abi : FlagArgs := {values := [("--set-os-abi", .inl name)]}
    let path : FlagArgs := {values := [("--set-rpath", .inr text)]}
    let grouped : FlagArgs := {path with values := abi.values ++ path.values}
    let made ← (do
      let staged ← classActions abi src
      let out ← IO.ofExcept (ClassView.setClassPath staged text false none 4096 false)
      pure (staged, out)).toBaseIO
    match made with
    | .error e => IO.println s!"{old}/{name} construction {e}"
    | .ok (staged,out) =>
      for (key,a,b) in [("group-original",grouped,src),("path-original",path,src),("path-staged",path,staged)] do
        IO.FS.writeBinFile dest "sentinel".toUTF8
        let r ← (publishPathOrNeeded a {} dest b out).toBaseIO
        let got ← IO.FS.readBinFile dest
        match r with
        | .ok () => IO.println s!"{old}/{name} {key} ok={got == out} abi={got[7]!}"
        | .error e => IO.println s!"{old}/{name} {key} {e}, untouched={got == "sentinel".toUTF8}"
