import Patchelf.Main
open Patchelf Elf CLI
#eval show IO Unit from do
 let root ← IO.FS.realPath "."
 let kind := (← IO.getEnv "OUTPUT_KIND").getD "actual"
 for file in ["add-needed-anchor.2","add-needed-anchor-stripped.2"] do
  let orig := (root/"data"/file).toString
  for (key,args) in [("empty",["--replace-needed","libfoo.so",""]),
    ("suffix",["--replace-needed","libfoo.so","foo.so"]),
    ("present",["--replace-needed","libfoo.so","libbar.so"]),
    ("absent",["--replace-needed","absent.so","foo"]),
    ("kept",["--no-clobber-old-sections","--replace-needed","libfoo.so","foo"])] do
   let dst := orig++"."++key++"."++kind
   IO.FS.writeBinFile dst "SENTINEL".toUTF8
   let rc ← _root_.main (args++["--output",dst,orig])
   IO.println s!"{file} {key} rc {rc} size {(← IO.FS.readBinFile dst).size}"
