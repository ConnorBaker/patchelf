import SlotPackage
import Patchelf.Main
open Patchelf Elf CLI ClassView OrderedAdd CursorProvider
#eval show IO Unit from do
  let files := ((← IO.getEnv "PACKAGE_CASES").getD "").splitOn ";"
  for file in files do
    let src ← IO.FS.readBinFile file
    let some q := dependencyCursor src | throw (IO.userError s!"missing cursor {file}")
    let suffix := file.endsWith ".2"
    let old := if suffix then "libfoo.so" else "libbar.so"
    let name := if suffix then "foo.so" else "libfoo.so"
    let out := file++".normal"
    IO.FS.writeBinFile out "SENTINEL".toUTF8
    let rc ← _root_.main ["--replace-needed",old,name,"--output",out,file]
    let actual ← IO.FS.readBinFile out
    match fromOriginal src old.toUTF8 name.toUTF8 q with
    | .ok r =>
      unless !file.endsWith "no-common" && rc==0 && r.val==actual do throw (IO.userError "qualified file differs")
      IO.println s!"{file} rc={rc} certified={r.val.size} byte equality"
    | .error why =>
      unless file.endsWith "no-common" && rc==1 && actual=="SENTINEL".toUTF8 && why=="no common dependency index" do throw (IO.userError "modified refused destination")
      IO.println s!"{file} rc={rc} qualification declined: {why}"
