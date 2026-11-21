import OriginalCommand
open MixedStorage
#eval show IO Unit from do
  let text := "$ORIGIN/a".toUTF8
  for f in ["versym","disjoint","equal","both-b","watched"] do
    let src ← IO.FS.readBinFile ("../" ++ f)
    for (label,codes) in [("actual",[31,31,31,58,58,58,58]),("bad",[0,31,31,58,58,58,58])] do
      match fromOriginal src text "VER_2".toUTF8 codes with
      | .error msg => IO.println s!"{f}/{label} declined {msg}"
      | .ok q =>
        IO.FS.writeBinFile ("../proved-"++f++"-"++label) q.val
        IO.println s!"{f}/{label} public {q.val.size}, equals native {q.val == (← IO.FS.readBinFile "../expected")}"
