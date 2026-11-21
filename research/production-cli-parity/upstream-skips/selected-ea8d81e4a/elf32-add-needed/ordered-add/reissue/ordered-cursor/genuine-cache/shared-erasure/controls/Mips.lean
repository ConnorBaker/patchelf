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
  runCached "alias-0.so" ["--remove-needed","libfoo.so"] "alias-0.so"
  runCached "alias-1.so" ["--remove-needed","libfoo.so"] "alias-1.so"
  runCached "cpp-cache" ["--remove-needed","libfoo.so"] "cpp-cache"
  runCached "erased-empty-9.so" ["--remove-needed","libfoo.so"] "erased-empty-9.so"
  runCached "erased-info.so" ["--remove-needed","libfoo.so"] "erased-info.so"
  runCached "erased-section-symbol.so" ["--remove-needed","libfoo.so"] "erased-section-symbol.so"
  runCached "ignored-info.so" ["--remove-needed","libfoo.so"] "ignored-info.so"
  runCached "version-alias.so" ["--remove-needed","libfoo.so"] "version-alias.so"
