module
public import Patchelf.Elf.SourceInsertion.Preparation
public import Patchelf.Elf.SourceInsertion.SpliceWindow
@[expose] public section
open Patchelf Elf ClassView I386Image
namespace PoolAppend.DataCut
def run (src text : ByteArray) (tag page : Nat) : Except String ByteArray := do
  let o ← original src text
  let q ← o.prepare tag page
  return placed src q.stage.words o.cut q.stage.delta o.move
end PoolAppend.DataCut
