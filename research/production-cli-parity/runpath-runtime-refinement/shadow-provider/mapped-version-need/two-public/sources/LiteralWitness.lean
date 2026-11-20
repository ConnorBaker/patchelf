import Swap
open Patchelf.Research.NeededPublic
#eval show IO Unit from do
  let _ ← IO.ofExcept spelling
  IO.println "acquired literal argument witness"
