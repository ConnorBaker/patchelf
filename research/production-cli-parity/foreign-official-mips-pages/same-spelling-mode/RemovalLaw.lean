import Patchelf.Elf.ClassPathSlot
namespace Patchelf.Elf.ClassView
def originalRemoval (src : ByteArray) (names : List ByteArray) (paths : Bool) : Except String MipsRemoval.SourcePlan := do
  let v ← view src
  let dyn ← v.section src ".dynamic"
  let some pool := v.sections[dyn.link]? | throw "missing linked string table"
  need (dyn.kind == 6 && pool.kind == 3) "expected a linked DYNAMIC and string table"
  let linked ← v.dynamicStrings src
  let mut roles : List DynamicStringRole := [⟨dyn.file,← v.format.rows src dyn.file,pool.file⟩]
  let mut reads := v.compactionReads dyn
  let p := fun i => v.format.field src v.format.program (v.phBase i)
  for (_,layers,origins) in ← phtWorlds v p .both do
    for origin in origins do
      reads := ⟨origin,v.pht.len⟩ :: reads
      let (addr,rows) ← v.mappedDynamic src layers origin
      let table ← v.runtimeOrigin (some layers) src addr ((rows.size+1)*v.format.dynamic.size)
      let (text,bytes) ← v.mappedPool src layers rows
      let strs ← v.runtimeOrigin (some layers) src text bytes.size
      unless roles.any (fun r => r.table == table && r.pool == strs) do roles := ⟨table,rows,strs⟩ :: roles
  let mut words : StoredNeeded.Words := []
  for r in roles do
    let _ ← refStrings (r.pool.bytes src) r.rows
    words := (← neededAssignments src v.format r names paths) ++ words
    reads := r.pool :: reads
  return ⟨linked,words,reads.eraseDups⟩


set_option maxHeartbeats 800000 in
theorem removal_eq (src : ByteArray) (names : List ByteArray) (paths : Bool) :
    MipsRemoval.prepare src names paths = originalRemoval src names paths := by
  simp only [MipsRemoval.prepare, originalRemoval, View.mipsTables, View.mappedDynamic, bind_assoc,
    pure_bind, List.nil_append]
  rfl
end Patchelf.Elf.ClassView
