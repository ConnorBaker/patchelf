import Patchelf.Main
open Patchelf Elf ClassView StoredNeeded MappedRequirements NeededReplacement
def optionalNames (src : ByteArray) : Except String (List (Array (Nat × Option String))) := do
  let old ← providerRows src (← view src)
  return old.map fun (rs : Array (Nat × Option ByteArray)) => rs.filterMap fun (tag,n) =>
    if tag == 0x7fffffff || tag == 0x6ffffefc then some (tag,n.map String.fromUTF8!) else none
#eval show IO Unit from do
  for k in ["coherent","partial"] do
    for i in [29,30,31] do
      let f := s!"{k}-{i}"
      let src ← IO.FS.readBinFile f
      let dst := f++".actual"
      IO.FS.writeBinFile dst "SENTINEL".toUTF8
      let rc ← _root_.main ["--set-rpath","$ORIGIN/b","--replace-needed","libchoice.so","VER_2","--output",dst,f]
      let bytes ← IO.FS.readBinFile dst
      IO.println s!"{f}: rc={rc}, sentinel={bytes=="SENTINEL".toUTF8}, source={repr (optionalNames src)}, chosen={repr (optionalNames bytes)}"
