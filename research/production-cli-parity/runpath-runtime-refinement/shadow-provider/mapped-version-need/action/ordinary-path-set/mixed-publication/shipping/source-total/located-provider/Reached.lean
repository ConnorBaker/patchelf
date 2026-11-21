import Patchelf.Main
#eval show IO Unit from do
  let cases := ((← IO.getEnv "CASES").get!).splitOn ","
  for file in cases do
    for newName in ["VER_2","a"] do
      let out := file++"-"++newName++".actual"
      IO.FS.writeBinFile out "sentinel".toUTF8
      let status ← main ["--set-rpath","$ORIGIN/a","--replace-needed","libchoice.so",newName,"--output",out,file]
      IO.println s!"{file}/{newName} {status}"
