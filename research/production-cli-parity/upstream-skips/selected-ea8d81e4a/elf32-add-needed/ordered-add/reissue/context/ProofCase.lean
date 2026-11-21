import ReissuePublic
open Patchelf Elf CLI ClassView OrderedAdd
#eval show IO Unit from do
  for n in ["ordinary","add-needed-anchor","add-needed-anchor-stripped"] do
    for (suffix,name) in [(".first","libbar.so"),(".first.libbar.so","libfoo.so")] do
      let f := "data/"++n++suffix
      let b ← IO.FS.readBinFile f
      let want ← IO.FS.readBinFile (f++if suffix==".first" then ".libbar.so" else ".third")
      match Reissue.publish b name.toUTF8 with
      | .error why => IO.println s!"{n} {suffix} refused {why}"
      | .ok result => IO.println s!"{n} {suffix} {result.val.size} matches={result.val == want}"
