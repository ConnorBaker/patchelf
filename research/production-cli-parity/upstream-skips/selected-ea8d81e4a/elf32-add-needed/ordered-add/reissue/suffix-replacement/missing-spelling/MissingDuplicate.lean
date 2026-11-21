import Patchelf.Main
open Patchelf Elf CLI ClassView OrderedAdd
#eval show IO Unit from do
 for (file,old) in [("data/add-needed-anchor.2.missing-normal","libbar.so"),("data/foo-linked-only","libfoo.so")] do
  let src ← IO.FS.readBinFile file
  let some q := dependencyCursor src | throw (IO.userError "no cursor")
  let views := fun b => (dependencyReadings b q).map fun ns => ns.map (·.map String.fromUTF8!)
  IO.println s!"{file} before={repr (views src)}"
  let dst := file++".dupe"
  IO.FS.writeBinFile dst "SENTINEL".toUTF8
  let rc ← _root_.main ["--replace-needed",old,"foo","--output",dst,file]
  let bytes ← IO.FS.readBinFile dst
  IO.println s!"return={rc}, out={repr (views bytes)}, sentinel={bytes=="SENTINEL".toUTF8}"
