import OriginalCommand
import Patchelf.Main
open MixedStorage
#eval show IO Unit from do
  let text := "$ORIGIN/a"
  for f in ["versym","disjoint","equal","both-b","watched"] do
    let srcPath := "../" ++ f
    let dst := "../normal-" ++ f
    let src ← IO.FS.readBinFile srcPath
    let rc ← _root_.main ["--set-rpath",text,"--replace-needed","libchoice.so","VER_2","--output",dst,srcPath]
    IO.println s!"{f} normal {rc}"
    for (label,codes) in [("actual",[31,31,31,58,58,58,58]),("bad",[0,31,31,58,58,58,58])] do
      match fromOriginal src text.toUTF8 "VER_2".toUTF8 codes with
      | .error msg => IO.println s!"{f}/{label} declined {msg}"
      | .ok q =>
        unless rc == 0 && q.val == (← IO.FS.readBinFile dst) do throw (IO.userError "public output mismatch")
        if f == "versym" && q.val != (← IO.FS.readBinFile "../expected") then throw (IO.userError "native output mismatch")
        IO.println s!"{f}/{label} proven {q.val.size} identical normal"
