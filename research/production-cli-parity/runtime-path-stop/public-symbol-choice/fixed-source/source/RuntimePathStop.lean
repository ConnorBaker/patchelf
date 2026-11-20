module
public import Patchelf.Elf.ClassDynamicRows
public import Patchelf.Elf.StoredRunpathReader
@[expose] public section
namespace Patchelf.Elf.ClassView.RuntimePathStop
open StoredNeeded StoredRunpath

/-- Numeric owners keep separate pools; partial bytes after a complete NULL
are outside the active table. No symbol-table association is required. -/
def header (size : Nat) : Q Header := do
  let (v,program,sectionRow) ← tables size
  let f := v.format
  let machine ← scalar f (f.header.locate .machine 0)
  guardQ (f.wide && !f.msb && v.objType == 3 && machine == 183) "runtime path stop requires AArch64 ET_DYN"
  let pi ← liftE (uniqueIndex v.segments (·.kind == 2) "runtime DYNAMIC")
  let p := program pi
  let runtime ← liftE (v.backingWith size program (p .address) (p .fileSize))
  guardQ (runtime.pos == p .offset) "runtime DYNAMIC origin differs"
  let di ← liftE (uniqueIndex v.sections (·.kind == 6) "linked DYNAMIC")
  let some dyn := v.sections[di]? | fail "missing linked DYNAMIC"
  guardQ (dyn.file.within size && dyn.file.pos == runtime.pos) "DYNAMIC file origins differ"
  let some pool := v.sections[dyn.link]? | fail "missing linked string pool"
  guardQ (pool.kind == 3 && pool.file.within size) "invalid linked string pool"
  return ⟨v,program,sectionRow,dyn,pool,runtime⟩

def pool (h : Header) (size : Nat) (rows : List Row) : Except String Span := do
  h.v.backingWith size h.program (← uniqueValue rows 5) (← uniqueValue rows 10)

structure Read where
  head : Header
  trace : List Span
  rows : List Row
  runtimePool : Span
  linkedRefs : Array (Nat × ByteArray)
  runtimeRefs : Array (Nat × ByteArray)

def read (src : ByteArray) : Except String Read := do
  let (h,ss) ← (header src.size).run src
  let rows ← h.rows src
  let runtime ← pool h src.size rows
  let kept := (rows.filter DynamicRows.retained).toArray
  return ⟨h,ss,rows,runtime,← refStrings (h.pool.file.bytes src) kept,
    ← refStrings (runtime.bytes src) kept⟩

/-- Semantic survivors and only the scalar columns that differ at their new
positions. The residual NULL value and every post-stop byte are untouched. -/
def survivorCells (rows : List Row) (field : Nat → Slot → Span) : List (Span × Nat) :=
  let kept := rows.filter DynamicRows.retained
  kept.zipIdx.flatMap (fun (row,i) =>
    [(field i .tag,row.1),(field i .value,row.2)]) ++
    [(field kept.length .tag,0)]

def Read.cells (r : Read) := survivorCells r.rows r.head.field

def changedWords (f : Format) (src : ByteArray) (cells : List (Span × Nat)) : Words :=
  cells.filterMap fun (s,value) =>
    if scalarAt f src s == value then none
    else some (s,encode f s.len value)

def Read.words (r : Read) (src : ByteArray) := changedWords r.head.v.format src r.cells

def Read.frame (r : Read) (src : ByteArray) : List Span :=
  r.trace ++ [r.head.pool.file,r.runtimePool] ++
    (r.cells.filterMap fun (s,value) => if scalarAt r.head.v.format src s == value then some s else none) ++
    (r.head.v.sections.toList.filter (fun s => s != r.head.dyn && s.kind != 8)).map (·.file) ++
    (r.head.v.segments.toList.filter (fun p => ![1,2,0x6474e552].contains p.kind)).map (·.file)

/-- Preserve an absent path byte for byte. For a present path, the original
rows determine the surviving fields; overlapping owners must agree on them. -/
def remove (src : ByteArray) : Except String ByteArray := do
  let r ← read src
  if r.rows.all DynamicRows.retained then return src
  let words := r.words src
  if Licensed src words (r.frame src) then return emit src words
  else throw "path stop conflicts with an elected source read"
end Patchelf.Elf.ClassView.RuntimePathStop

namespace Patchelf.Elf.ClassView
abbrev removeRuntimePaths := RuntimePathStop.remove
end Patchelf.Elf.ClassView
