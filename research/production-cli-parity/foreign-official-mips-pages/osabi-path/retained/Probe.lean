import Patchelf.CLI.Flags
open Patchelf CLI Elf ClassView
def observer (src : ByteArray) : Except String (List (Nat × Option UInt8 × Option UInt8)) := do
  let worlds ← mipsPathObjects src
  worlds.mapM fun (pg,obs) => do
    let some (_,_,named,sz,loaded) := obs.find? (fun x => x.1==37 && x.2.1==50) | throw "missing __FRAME_END__"
    need (sz == 1) "wrong object width"
    return (pg,named.bind (·[0]?),loaded.bind (·[0]?))
def main (args : List String) : IO Unit := do
  let [srcfile,stagedfile,finalfile,dest] := args | throw (IO.userError "src staged final dest")
  let src ← IO.FS.readBinFile srcfile
  let abi : FlagArgs := {values:=[("--set-os-abi",.inl "Linux")]}
  let text := "/nonexistent".toUTF8
  let path : FlagArgs := {values:=[("--set-rpath",.inr text)]}
  let staged ← classActions abi src
  let out ← IO.ofExcept (setClassPath staged text false none 4096 false)
  unless staged == (← IO.FS.readBinFile stagedfile) && out == (← IO.FS.readBinFile finalfile) do
    throw (IO.userError "f400 standalone output differs")
  let old ← IO.ofExcept (observer src)
  let middle ← IO.ofExcept (observer staged)
  let fresh ← IO.ofExcept (observer out)
  let expect := srcfile.endsWith "at8"
  unless (old==middle)==expect && middle==fresh && !old.isEmpty do throw (IO.userError "object controls")
  let checked := mipsModePublication staged out text 29
  unless checked.isOk && out[7]! == 3 do throw (IO.userError "requested mode, spelling or OSABI")
  IO.FS.writeBinFile dest "sentinel".toUTF8
  publishPathOrNeeded path {} dest src out
  unless (← IO.FS.readBinFile dest)==out do throw (IO.userError "file differs")
  IO.println (old,middle,fresh,checked.isOk)
