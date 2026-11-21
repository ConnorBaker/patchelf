import Patchelf.Main
#eval show IO Unit from do
  let file := (← IO.getEnv "PKG").get!
  IO.println (← main ["--set-rpath","$ORIGIN/a","--replace-needed","libchoice.so","VER_2","--output",file++".actual",file])
