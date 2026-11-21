import SlotPackage
import Patchelf.Main
open Patchelf Elf CLI ClassView OrderedAdd CursorProvider
#eval show IO Unit from do
  let files := ((← IO.getEnv "PACKAGE_CASES").getD "").splitOn ";"
  for file in files do
    let src ← IO.FS.readBinFile file
    let some q := dependencyCursor src | throw (IO.userError "no cursor")
    let dest := file++".actual"
    let rc ← _root_.main ["--replace-needed","libfoo.so","libbar.so","--output",dest,file]
    let .ok cert := fromOriginal src "libfoo.so".toUTF8 "libbar.so".toUTF8 q |
      throw (IO.userError "prior admitted original declined")
    unless rc==0 && (← IO.FS.readBinFile dest)==cert.val && cert.val==(← IO.FS.readBinFile (file++"-replace")) do
      throw (IO.userError "prior byte identity failed")
    IO.println s!"{file} {cert.val.size}: exact prior and normal publication"
