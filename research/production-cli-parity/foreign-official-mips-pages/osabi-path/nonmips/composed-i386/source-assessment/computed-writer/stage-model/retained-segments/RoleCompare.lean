import SourcePayload
import StageModel
import FinishSegments
open Patchelf Elf ClassView StoredNeeded PoolAppend I386Image
private def run (b : ByteArray) : Except String (Bool × Bool × Nat × Nat × List UInt8 × List UInt8) := do
  let req := "$ORIGIN/libs".toUTF8
  let o ← original b req
  let q ← o.prepare 29 4096
  let _ ← q.observe o
  let p := q.stage.model o
  let some h := o.v.segments[7]? | throw "missing old"
  let some k := p.v.segments[7]? | throw "missing new"
  let osBefore ← osPathPayloads b
  let osFinal ← osPathPayloads p.out
  return (osBefore==osFinal,(finishSegments o.v p.v b p.out (.ok true)).isOk,
    h.file.pos,k.file.pos,(h.file.bytes b).data.toList,(k.file.bytes p.out).data.toList)
def main (files : List String) : IO Unit := do
  for path in files do
    IO.println s!"{path} {repr (run (← IO.FS.readBinFile path))}"
