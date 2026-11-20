module
public import Patchelf.Elf.PathSymbolNames

@[expose] public section
namespace Patchelf.Elf.ClassView

/-- An unchanged file can establish absence through a first NULL within the
mapped memory span when the positive file-size prefix ends too soon. Glibc
walks to the sentinel; the memory span is an explicit finite source bound. -/
def memoryPathTags (src : ByteArray) : Except String (Bool × Array (Nat × Nat)) := do
  let v ← view src
  let f := v.format
  need (f.wide && !f.msb && v.objType == 3 && f.field src f.header 0 .machine == 183)
    "memory-bounded removal requires AArch64 ET_DYN"
  let mut short := false
  let mut paths := #[]
  for sec in v.sections do
    if sec.kind == 6 then
      need (sec.file.within src.size) "linked DYNAMIC outside file"
      let rows ← f.rows src ⟨sec.file.pos,sec.file.len/f.dynamic.size*f.dynamic.size⟩
      paths := paths ++ rows.filter (fun row => pathTag row.1)
  for (_,layers,origins) in (← phtWorlds v (fun i => f.field src f.program (v.phBase i)) .both) do
    for origin in origins do
      let row := fun i => f.field src f.program (origin+i*f.program.size)
      let i ← uniqueIndex (Array.range v.segments.size) (fun i => row i .kind == 2) "runtime DYNAMIC"
      let fileSize := row i .fileSize
      let memorySize := row i .memorySize
      need (0 < fileSize && fileSize ≤ memorySize && memorySize ≤ src.size) "unsupported DYNAMIC memory bound"
      let rows ← v.activeRuntimeRows src (row i .address) memorySize (some layers)
      paths := paths ++ rows.filter (fun row => pathTag row.1)
      if fileSize/f.dynamic.size ≤ rows.size then short := true
  return (short,paths)

def pathlessMemory (src : ByteArray) : Except String Unit := do
  let found ← memoryPathTags src
  need (found.1 && found.2.isEmpty) "no extended pathless DYNAMIC observation"

theorem pathlessMemory_of_source (read : memoryPathTags src = .ok (true,#[])) :
    pathlessMemory src = .ok () := by
  simp only [pathlessMemory, read, Bind.bind, Except.bind]
  rfl

end Patchelf.Elf.ClassView
