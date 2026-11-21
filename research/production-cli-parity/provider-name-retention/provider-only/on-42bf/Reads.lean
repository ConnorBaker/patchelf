import Patchelf.Elf.MixedPathSpelling
open Patchelf.Elf ClassView NeededReplacement
private def roles (bs : ByteArray) : Except String (List (Array (Nat × Option (Array UInt8)))) := do
  let all ← providerRows bs (← view bs)
  return all.map fun rows => rows.filterMap fun (tag, value) =>
    if [1,15,29,0x6ffffefa,0x6ffffefc].contains tag then some (tag,value.map ByteArray.data) else none
#eval show IO Unit from do
  for n in ["pathless","duplicate","pathless-split"] do
    for ext in [".src",".normal"] do
      let s := n++ext
      IO.println (s,roles (← IO.FS.readBinFile s))
