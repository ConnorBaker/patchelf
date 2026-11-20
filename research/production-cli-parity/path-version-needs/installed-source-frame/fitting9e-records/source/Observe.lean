import RolePool
open Patchelf.Elf ClassView StoredNeeded MappedRequirements VersionSupport.PoolRecords
private def inspect (a b : Image) : Except String (Nat × Nat) := do
  let es ← readDemandChain a.view a.bytes a.pages a.pool a.base
  let mut count := 0
  for e in es do
    for (s,i) in e.reads.zipIdx do
      let addr := translate a b s.pos
      need (a.base ≤ s.pos && addr % 4 == 0 && addr+16 ≤ 256^b.view.format.word) "record geometry"
      let raw ← a.read s.pos 16
      need ((← b.read addr 16) == raw) "selected record bytes"
      let atName := a.view.format.read raw (if i == 0 then 4 else 8) 4
      let some old := a.pool.lookup atName | throw "unreadable original spelling"
      need (b.pool.lookup atName == some old) "changed selected name"
      count := count+1
  return (es.length,count)
def main (args : List String) : IO Unit := do
  let [left,right] := args | throw (IO.userError "expected two ELF files")
  let x ← IO.FS.readBinFile left
  let y ← IO.FS.readBinFile right
  let some s ← IO.ofExcept (pathNameSource x) | throw (IO.userError "original roles absent")
  let some t ← IO.ofExcept (pathNameSource y) | throw (IO.userError "target roles absent")
  let pairs := s.worlds.zip t.worlds
  for ((p,old),(q,new)) in pairs do
    unless p == q && old.length == new.length do throw (IO.userError "world changed")
    for (r,u) in old.zip new do
      let va ← IO.ofExcept (dynamicValue r.rows 0x6ffffffe "ambiguous" "absent")
      let vb ← IO.ofExcept (dynamicValue u.rows 0x6ffffffe "ambiguous" "absent")
      let (n,reads) ← IO.ofExcept (inspect (image s.view x r va) (image t.view y u vb))
      let before ← IO.ofExcept (PathVersionNeeds.role x s.view r)
      let after ← IO.ofExcept (PathVersionNeeds.role y t.view u)
      IO.println s!"page={p} providerRecords={n} selectedRows={reads} oldRoot={va} newRoot={vb} oldPoolSize={r.pool.size} newPoolSize={u.pool.size} poolBytesChanged={r.pool != u.pool} reopened={before == after}"
