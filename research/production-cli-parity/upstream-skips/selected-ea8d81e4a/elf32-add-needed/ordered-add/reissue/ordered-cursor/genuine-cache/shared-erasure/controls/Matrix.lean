import Patchelf.Main
open Patchelf Elf CLI ClassView StoredNeeded
def runCached (layout : String) (args : List String) (label : String) : IO Unit := do
  let dir := (← IO.getEnv "OUTPUT").getD "files"
  let name := dir++"/"++label
  IO.FS.writeBinFile name "sentinel".toUTF8
  let rc ← _root_.main (args ++ ["--output",name,layout])
  let out ← IO.FS.readBinFile name
  IO.println (label,rc,out.size)
#eval show IO Unit from do
  runCached "cached" ["--remove-needed","libbar.so","--add-needed","libbar.so"] "readd"
  runCached "cached" ["--add-needed","libbar.so","--remove-needed","libbar.so"] "reverse"
  runCached "cached" ["--remove-needed","libbar.so","--add-needed","libfoo.so"] "changed"
  runCached "cached" ["--remove-needed","missing.so"] "absent"
  runCached "cached" ["--remove-needed","libbar.so"] "remove"
  runCached "cached" ["--remove-needed","libbar.so","--add-needed","not-stored.so"] "unavailable"
  runCached "marked" ["--remove-needed","libbar.so","--add-needed","libbar.so"] "owned"
  runCached "alias" ["--remove-needed","libbar.so","--add-needed","libbar.so"] "alias"
  runCached "nocache" ["--remove-needed","libbar.so","--add-needed","libbar.so"] "uncached"
