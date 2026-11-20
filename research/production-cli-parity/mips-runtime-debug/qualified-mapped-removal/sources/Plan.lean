import Patchelf.Elf.MipsRuntime
namespace Patchelf.Elf.ClassView.MipsRemoval
structure SourcePlan where
  linked : Array (Nat × ByteArray)
  words : StoredNeeded.Words
  reads : List Span
def prepare (src : ByteArray) (names : List ByteArray) (paths : Bool) : Except String SourcePlan := do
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
    let pool := r.pool.bytes src
    let _ ← refStrings pool r.rows
    let table := StringTable.mk pool
    let keep := fun (row : Nat × Nat) => keepDynamicRef names paths row.1 (fun _ => (table.lookup row.2).getD {})
    words := (← DynamicRows.assignments src v.format ⟨r.table,r.rows⟩ keep) ++ words
    reads := r.pool :: reads
  return ⟨linked,words,reads.eraseDups⟩

def fromPlan (src : ByteArray) (names : List ByteArray) (paths : Bool) : Except String ByteArray := do
  let p ← prepare src names paths
  let out ← DynamicRows.write src p.words p.reads
  need ((← (← view out).dynamicStrings out) == keptDynamicStrings names paths p.linked) "linked MIPS removal differs"
  return out

theorem same (src : ByteArray) (names : List ByteArray) (paths : Bool) :
    removeMappedMips src names paths = fromPlan src names paths := by
  unfold removeMappedMips fromPlan prepare
  simp (config := {iota := false}) only [bind_assoc,bind_pure_comp]
  apply congrArg (fun k => view src >>= k)
  funext v
  apply congrArg (fun k => v.section src ".dynamic" >>= k)
  funext dyn
  cases v.sections[dyn.link]? <;> simp only [bind_assoc,bind_map_left,bind_pure_comp] <;> rfl
end Patchelf.Elf.ClassView.MipsRemoval
