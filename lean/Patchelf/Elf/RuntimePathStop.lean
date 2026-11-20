module
public import Patchelf.Elf.ClassPathSlot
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
def Read.cells (r : Read) : List (Span × Nat) :=
  let kept := r.rows.filter DynamicRows.retained
  kept.zipIdx.flatMap (fun (row,i) =>
    [(r.head.field i .tag,row.1),(r.head.field i .value,row.2)]) ++
    [(r.head.field kept.length .tag,0)]

def Read.words (r : Read) (src : ByteArray) : Words :=
  r.cells.filterMap fun (s,value) =>
    if scalarAt r.head.v.format src s == value then none
    else some (s,encode r.head.v.format s.len value)

def Read.frame (r : Read) (src : ByteArray) : List Span :=
  r.trace ++ [r.head.pool.file,r.runtimePool] ++
    (r.cells.filterMap fun (s,value) => if scalarAt r.head.v.format src s == value then some s else none) ++
    (r.head.v.sections.toList.filter (fun s => s != r.head.dyn && s.kind != 8)).map (·.file) ++
    (r.head.v.segments.toList.filter (fun p => ![1,2,0x6474e552].contains p.kind)).map (·.file)

structure Plan (src : ByteArray) where
  source : Read
  reading : read src = .ok source
  licensed : Licensed src (source.words src) (source.frame src)
  scan : Prefix src (source.words src) (source.frame src) source.head (source.rows.filter DynamicRows.retained)

def Plan.output (p : Plan src) := emit src (p.source.words src)

def Ready (src : ByteArray) (r : Read) : Prop :=
  Licensed src (r.words src) (r.frame src) ∧
    (prefix? src (r.words src) (r.frame src) r.head (r.rows.filter DynamicRows.retained)).isSome

def planAt (src : ByteArray) (r : Read) (reading : read src = .ok r) : Except String (Plan src) := do
  if licensed : Licensed src (r.words src) (r.frame src) then
    match prefix? src (r.words src) (r.frame src) r.head (r.rows.filter DynamicRows.retained) with
    | some proof => return ⟨r,reading,licensed,proof.down⟩
    | none => throw "path stop would discard a retained DYNAMIC row"
  else throw "path stop conflicts with an elected source read"

/-- Failed acquisition is an error; absence follows from the original scan. -/
def remove (src : ByteArray) : Except String ByteArray := do
  match reading : read src with
  | .error e => throw e
  | .ok r =>
    if r.rows.all DynamicRows.retained then return src
    else return (← planAt src r reading).output
end Patchelf.Elf.ClassView.RuntimePathStop

namespace Patchelf.Elf.ClassView
abbrev removeRuntimePaths := RuntimePathStop.remove
end Patchelf.Elf.ClassView
