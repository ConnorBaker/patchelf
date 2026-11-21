import StageModel
import FinishSegments
open Patchelf Elf ClassView StoredNeeded PoolAppend I386Image
private def status (x : Except String α) := match x with | .ok _ => "ok" | .error err => err
private def check (src raw : ByteArray) (tag : Nat) : Except String (String × String × String × List (Nat × Nat × Nat)) := do
  let o ← original src raw
  let q ← o.prepare tag 4096
  let s ← q.observe o
  let p := q.stage.model o
  let actual := insertDynamicString src raw tag false none 4096 false
  let framed := p.segmentFrame s.frame o.v src
  let run := finishSegments o.v p.v src p.out (.ok 7)
  let old := o.v.segments.toList.filter finishKind
  let xs := old.map fun r => (r.kind,r.file.pos,r.file.len)
  if let .ok target := actual then
    need (target==p.out) "actual inserted file differs"
  return (status framed,status run,status actual,xs)
def main (paths : List String) : IO Unit := do
  for path in paths do
    let src ← IO.FS.readBinFile path
    for tag in [15,29] do
      IO.println s!"{path} {tag} {repr (check src "$ORIGIN/libs".toUTF8 tag)}"
