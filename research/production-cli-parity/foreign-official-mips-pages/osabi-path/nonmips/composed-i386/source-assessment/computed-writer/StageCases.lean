import Preparation
open Patchelf Elf ClassView StoredNeeded PoolAppend
private def run (src text : ByteArray) (tag page : Nat) : Except String (Nat × Nat × Nat × Bool) := do
  let o ← original src text
  let p ← o.prepare tag page
  let (d,out) ← o.literalStage page p.tab p.sizeRow o.ids.size tag
  let actual ← insertDynamicString src text tag false none page false
  return (d,p.stage.words.length,out.size,out==actual)
def main : IO Unit := do
  let src ← IO.FS.readBinFile "/dev/shm/i386-prefix-integration/source.elf"
  for tag in [15,29] do
    for page in [4096,8192,33554432] do
      IO.println (tag,page,repr (run src "$ORIGIN/libs".toUTF8 tag page))
  IO.println ("empty",repr (run src ByteArray.empty 29 4096))
