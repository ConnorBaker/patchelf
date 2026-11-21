import IndexScalar
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded PoolIndex

deriving instance BEq for LoadPages, PathNameRole, PathNameSource

def main (args : List String) : IO Unit := do
  let [input, middle, output] := args | throw <| IO.userError "expected input, middle and output"
  let src ← IO.FS.readBinFile input
  let raw := "$ORIGIN/../lib".toUTF8
  let s ← IO.ofExcept (start src raw true)
  let projected ← IO.ofExcept (predict s)
  let mid := image s.plan src
  let some fresh ← IO.ofExcept (pathNameSource mid) | throw <| IO.userError "no middle roles"
  let q ← IO.ofExcept (enroll s)
  let emitted ← IO.ofExcept (moveRawPool src s.source raw true)
  let code := q.next.format.read q.result q.head.field.pos q.head.field.len
  let firstStrings := fun (a : PathNameSource) => a.linked[0]?.map (·.strings)
  unless emitted == q.result && code == s.plan.base.pool.size &&
    firstStrings s.source == firstStrings projected &&
    firstStrings fresh != firstStrings projected &&
    footprint fresh == footprint projected do throw <| IO.userError "unexpected observed selection"
  IO.println s!"value offset {q.head.field.pos}, selected scalar {code}, old pool length {s.plan.base.pool.size}"
  IO.FS.writeBinFile middle mid
  IO.FS.writeBinFile output emitted
