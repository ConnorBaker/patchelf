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
  runCached "cached" ["--remove-needed","libbar.so","--add-needed","@found.req"] "arg-found"
  runCached "cached" ["--remove-needed","libbar.so","--add-needed","@missing.req"] "arg-missing"
  runCached "pool-same" ["--remove-needed","libbar.so","--add-needed","@probe.req"] "arg-split-good"
  runCached "pool-different" ["--remove-needed","libbar.so","--add-needed","@probe.req"] "arg-split-bad"
  runCached "pool-different" ["--remove-needed","libbar.so","--add-needed","printf"] "arg-split-visible"
