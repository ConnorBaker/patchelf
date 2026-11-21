import Patchelf.Main
#eval show IO Unit from do
  for n in ["add-needed-anchor.2","add-needed-anchor-stripped.2","ordinary.2"] do
    let src ← IO.FS.readBinFile n
    for (old,name) in [("libfoo.so","libbar.so"),("libfoo.so","libfoo.so"),("absent.so","libbar.so")] do
      let expected ← if old != name && old != "absent.so" then IO.FS.readBinFile (n++"-replace") else pure src
      let out := n++".out"
      IO.FS.writeBinFile out "original destination".toUTF8
      let rc ← _root_.main ["--replace-needed",old,name,"--output",out,n]
      let emitted ← IO.FS.readBinFile out
      unless rc == 0 && expected == emitted && (← IO.FS.readBinFile n) == src do
        throw (IO.userError "ordinary command or source identity mismatch")
      IO.println s!"{n} {old}->{name}: {emitted.size} bytes"
