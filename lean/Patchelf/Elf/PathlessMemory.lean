module
public import Patchelf.Elf.PathSymbolNames
public import Patchelf.Elf.PrintedRunpath

@[expose] public section
namespace Patchelf.Elf.ClassView

abbrev MemoryDynamicRows := Array (Nat × Nat)

/-- Enumerate the original linked rows and the physically backed runtime prefix
through the first NULL, using each selected PT_DYNAMIC memory extent as a bound. -/
def foldMemoryPathTables (src : ByteArray) (initial : α)
    (linked : α → View → Section → MemoryDynamicRows → Except String α)
    (mapped : α → View → List LoadPages → Bool → MemoryDynamicRows → Except String α) : Except String α := do
  let v ← view src
  let f := v.format
  need (f.wide && !f.msb && v.objType == 3 && f.field src f.header 0 .machine == 183)
    "memory-bounded removal requires AArch64 ET_DYN"
  let mut state := initial
  for sec in v.sections do
    if sec.kind == 6 then
      need (sec.file.within src.size) "linked DYNAMIC outside file"
      let rows ← f.rows src ⟨sec.file.pos,sec.file.len/f.dynamic.size*f.dynamic.size⟩
      state ← linked state v sec rows
  for (_,layers,origins) in (← phtWorlds v (fun i => f.field src f.program (v.phBase i)) .both) do
    for origin in origins do
      let row := fun i => f.field src f.program (origin+i*f.program.size)
      let i ← uniqueIndex (Array.range v.segments.size) (fun i => row i .kind == 2) "runtime DYNAMIC"
      let fileSize := row i .fileSize
      let memorySize := row i .memorySize
      need (0 < fileSize && fileSize ≤ memorySize && memorySize ≤ src.size) "unsupported DYNAMIC memory bound"
      let rows ← v.activeRuntimeRows src (row i .address) memorySize (some layers)
      state ← mapped state v layers (fileSize/f.dynamic.size ≤ rows.size) rows
  return state

/-- A separate-debug object has no file DYNAMIC rows, and every active
program-table view selects a zero-filled first tag at the recorded address. -/
def separateDebugPath (src : ByteArray) : Except String Unit := do
  let v ← view src
  let f := v.format
  need (f.wide && !f.msb && f.field src f.header 0 .machine == 183) "not native ELF64 AArch64"
  need (PrintPath.noLinkedData src v && !(v.sections.any (·.kind == 11)))
    "file has declared dynamic data"
  let #[physical] := v.dynamicExtents src v.pht.pos | throw "expected a separate-debug DYNAMIC"
  need (physical.len == 0) "declared program DYNAMIC has file data"
  let ph := fun i => f.field src f.program (v.phBase i)
  let world ← phtWorlds v ph .both
  need (!world.isEmpty) "no admitted loader page sizes"
  for (_,layers,origins) in world do
    for origin in origins do
      let row := fun i => f.field src f.program (origin+i*f.program.size)
      let i ← uniqueIndex (Array.range v.segments.size) (fun i => row i .kind == 2) "runtime DYNAMIC"
      need (row i .fileSize == 0 && row i .memorySize ≥ 8) "DYNAMIC has file data or a partial tag"
      for j in [:8] do
        let .zero := initialByte layers (row i .address+j) | throw "DYNAMIC tag is not zero-filled"

def memoryPathTags (src : ByteArray) : Except String (Bool × Array (Nat × Nat)) :=
  let add := fun (found : Bool × MemoryDynamicRows) (short : Bool) (rows : MemoryDynamicRows) =>
    (found.1 || short, found.2 ++ rows.filter (fun r => pathTag r.1))
  foldMemoryPathTables src (false,#[]) (fun state _ _ rows => pure (add state false rows))
    (fun state _ _ short rows => pure (add state short rows))

/-- Every role supplies exactly the requested occurrence. The only extension
of a declared string-pool window is its first NUL exactly at the exclusive end. -/
def memorySamePath (src text : ByteArray) (force : Bool) : Except String Unit := do
  need (!text.isEmpty && !text.data.contains 0) "expected a nonempty C string"
  let index := fun (rows : MemoryDynamicRows) => do
    let #[(tag,i)] := rows.filter (fun r => pathTag r.1) | throw "expected one path in every role"
    need (tag == (if force then 15 else 29)) "different path mode"
    pure i
  let extended ← foldMemoryPathTables src false (fun found v sec rows => do
    let i ← index rows
    let some pool := v.sections[sec.link]? | throw "missing linked pool"
    need (pool.kind == 3 && pool.file.within src.size &&
      (StringTable.mk (pool.file.bytes src)).lookup i == some text) "different linked path"
    return found) (fun found v layers short rows => do
    let i ← index rows
    let addr ← dynamicValue rows 5 "ambiguous runtime string address" "missing runtime string address"
    let size ← dynamicValue rows 10 "ambiguous runtime string size" "missing runtime string size"
    need (i+text.size ≤ size) "path body exceeds declared runtime string pool"
    let (_,_) ← v.mappedPool src layers rows
    let bytes ← v.runtimeBytes (some layers) src (addr+i) (text.size+1)
    need (bytes == text.push 0) "different mapped path"
    return found || short || i+text.size == size)
  need extended "no extended original path observation"

def pathlessMemory (src : ByteArray) : Except String Unit := do
  let found ← memoryPathTags src
  need (found.1 && found.2.isEmpty) "no extended pathless DYNAMIC observation"

theorem pathlessMemory_of_source (read : memoryPathTags src = .ok (true,#[])) :
    pathlessMemory src = .ok () := by
  simp only [pathlessMemory, read, Bind.bind, Except.bind]
  rfl

end Patchelf.Elf.ClassView
