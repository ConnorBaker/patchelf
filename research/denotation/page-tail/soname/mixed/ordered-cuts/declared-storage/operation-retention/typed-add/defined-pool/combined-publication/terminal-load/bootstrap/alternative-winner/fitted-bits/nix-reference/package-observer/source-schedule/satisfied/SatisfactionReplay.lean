import Satisfied
open Patchelf Elf ClassView StoredNeeded MappedPathSet CLI SourceWindow

def main (argv : List String) : IO UInt32 := do
  let [path,dest,va,key] := argv | return 2
  let raw := "$ORIGIN/new".toUTF8
  let input ← IO.FS.readBinFile path
  let registered := observers va.toNat! 191 key.toUTF8
  let opts : Options := {consumers := registered}
  let fixed := (StoredSet.onOriginal input raw).isSome
  let same := checkFileContext opts input input
  let ready := pathOrNeededBytes (args raw dest path) opts input input
  let identity := ready.toOption.any (fun (b,subject) => b == input && subject.isNone)
  if fixed && !identity then throw (IO.userError "satisfied path identity disagrees")
  IO.println s!"sourceFixed={fixed} exactNoWarning={identity} contextAgrees={same.isOk}"
  let goal := fun src text => proposal src text key.toUTF8 va.toNat! 191
  runFlags ["--set-rpath","$ORIGIN/new","--output",dest,path] true
    (fun _ => registered) (fun _ => some goal)
