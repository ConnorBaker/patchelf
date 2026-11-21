import Patchelf.Main
open Patchelf Elf CLI
#eval show IO Unit from do
 for n in ["add-needed-anchor.2","add-needed-anchor-stripped.2","ordinary.2"] do
  let src ← IO.FS.readBinFile n
  for (old,newName) in [("libfoo.so","libbar.so"),("libfoo.so","libfoo.so"),("absent.so","libbar.so")] do
    let expected ← if old=="libfoo.so" && newName=="libbar.so" then IO.FS.readBinFile (n++"-replace") else pure src
    let r := preparedCursorProvider src old.toUTF8 newName.toUTF8
    let out := n++".trial"
    IO.FS.writeBinFile out "sentinel".toUTF8
    let rc ← _root_.main ["--replace-needed",old,newName,"--output",out,n]
    let actual ← IO.FS.readBinFile out
    unless r.toOption == some expected && rc==0 && actual==expected do
      throw (IO.userError s!"{n} {old} {newName} direct={repr (r.map (·.size))} status={rc}")
    IO.println s!"{n} {old}->{newName}: direct and published bytes match"
