import Patchelf.Main
#eval show IO Unit from do
  IO.FS.writeBinFile "normal" "sentinel".toUTF8
  let status ← _root_.main ["--set-rpath","$ORIGIN/b","--replace-needed","libchoice.so","VER_2","--output","normal","src"]
  if status != 0 || (← IO.FS.readBinFile "normal") != (← IO.FS.readBinFile "coherent-29.actual") then
    throw (IO.userError "ordinary command differs")
  IO.println "Normal Main equals the independently certified output."
