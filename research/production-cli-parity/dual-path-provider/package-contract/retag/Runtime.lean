import Selected
import Patchelf.Elf.Writer
import Patchelf.Elf.PrintedRunpath
import Patchelf.Elf.RuntimePathStop
import Patchelf.Elf.Splice

namespace RetagPackage
open Patchelf.Elf ClassView StoredNeeded StoredRunpath

/-- The PT and mapped pool determine these rows. The shared tables query also
    reads the section headers, and refStrings validates NEEDED, SONAME and both path tags. -/
def read (src : ByteArray) : Except String (Array (Nat × ByteArray)) := do
  let ((v,p,_),_) ← (tables src.size).run src
  let i ← uniqueIndex v.segments (·.kind == 2) "runtime DYNAMIC"
  let d := p i
  let t ← v.backingWith src.size p (d .address) (d .fileSize)
  need (t.pos == d .offset) "DYNAMIC file origin differs"
  let rows ← PrintPath.runtimeRows src v.format t
  let pool ← v.backingWith src.size p (← uniqueValue rows 5) (← uniqueValue rows 10)
  refStrings (pool.bytes src) rows.toArray

/-- The section consumer selects its table and pool by type and numeric link. -/
def linkedRead (src : ByteArray) : Except String (Array (Nat × ByteArray)) := do
  let ((v,_,_),_) ← (tables src.size).run src
  let i ← uniqueIndex v.sections (·.kind == 6) "linked DYNAMIC"
  let some dyn := v.sections[i]? | throw "missing linked DYNAMIC"
  let some pool := v.sections[dyn.link]? | throw "missing linked pool"
  need (pool.kind == 3) "invalid linked STRTAB"
  let rows ← PrintPath.runtimeRows src v.format dyn.file
  refStrings (pool.file.bytes src) rows.toArray

/-- Direct nonsecure dependency, with its already-loaded answer supplied by the
    fixed process context. A slash-free unresolved name searches the active path. -/
structure Context (Dir Obj : Type) where
  expand : ByteArray → List Dir
  env : List Dir
  fallback : List Dir
  expandName : ByteArray → ByteArray := id
  resident : ByteArray → Option Obj
  direct : ByteArray → Option Obj := fun _ => none
  lookup : ByteArray → Dir → Option Obj

def Context.searchName (c : Context Dir Obj) (raw : ByteArray) (refs : Array (Nat × ByteArray)) :=
  let name := c.expandName raw
  (c.resident name).orElse fun _ =>
    if name.data.contains 47 then c.direct name else
      (SelectedPath.search c.expand c.env c.fallback refs).findSome? (c.lookup name)

/-- Outer none means the occurrence is absent. Each enrolled occurrence uses
    its reached process context. The optional directory walk models traversable misses. -/
def Context.provider (c : Context Dir Obj) (occurrence : Nat) (refs : Array (Nat × ByteArray)) :=
  ((refs.filter (·.1 == 1))[occurrence]?).map fun row => c.searchName row.2 refs

abbrev writes (pos : Nat) : Words := [(⟨pos,8⟩,Writer.writeU64 15)]

theorem emitted {pos : Nat} {src : ByteArray} (fit : pos+8 ≤ src.size) :
    emit src (writes pos) = Encoder.splice src pos (Writer.writeU64 15) := by
  have size : (Writer.writeU64 15).size = 8 := rfl
  simp [writes,Encoder.splice,emit,oneCopy,size,Nat.min_eq_left (show 8 ≤ src.size-pos by omega),
    show pos + 8 ≤ src.size from fit]

/-- Replay the real PT extent. The existing prefix certificate uses section
    fields; original equality of the two file origins transports each field. -/
theorem rowsAt {src : ByteArray} {ws frame} {h : Header} {xs : List Row} {extent : Span}
    (prefixOK : Prefix src ws frame h xs) (license : Licensed src ws frame)
    (same : extent.pos = h.dyn.file.pos) (fits : extent.within src.size = true)
    (room : h.capacity ≤ extent.len / h.v.format.dynamic.size) :
    PrintPath.runtimeRows (emit src ws) h.v.format extent = .ok xs := by
  simp only [PrintPath.runtimeRows, emit_size, fits, need, ↓reduceIte]
  refine active_prefix (Nat.lt_of_lt_of_le prefixOK.room room) ?_ prefixOK.live ?_
  · intro i
    exact Prod.ext
      (by simpa [Header.field,same] using (prefixOK.tags i).decode license)
      (by simpa [Header.field,same] using (prefixOK.values i).decode license)
  · simpa [Header.field,same] using prefixOK.stop.decode license

/-- Every premise is read from the original bytes or the proposed single scalar
    assignment, including both header elections and the independently mapped pool. -/
structure Rights (src : ByteArray) (ws : Words) (refs : Array (Nat × ByteArray)) where
  head : Header
  trace : List Span
  frame : List Span
  index : Nat
  rows : List Row
  pool : Span
  roots : (tables src.size).run src = .ok ((head.v,head.program,head.sectionRow),trace)
  election : uniqueIndex head.v.segments (·.kind == 2) "runtime DYNAMIC" = .ok index
  table : head.v.backingWith src.size head.program (head.program index .address)
    (head.program index .fileSize) = .ok head.runtime
  origin : (head.runtime.pos == head.program index .offset) = true
  same : head.runtime.pos = head.dyn.file.pos
  fits : head.runtime.within src.size = true
  sectionIndex : Nat
  sectionElection : uniqueIndex head.v.sections (·.kind == 6) "linked DYNAMIC" = .ok sectionIndex
  selectedSection : head.v.sections[sectionIndex]? = some head.dyn
  linkedPool : head.v.sections[head.dyn.link]? = some head.pool
  stringType : (head.pool.kind == 3) = true
  sectionFits : head.dyn.file.within src.size = true
  linkedCopied : head.pool.file ∈ frame
  linkedNames : refStrings (head.pool.file.bytes src) rows.toArray = .ok refs
  copied : ∀ s ∈ trace, s ∈ frame
  poolCopied : pool ∈ frame
  license : Licensed src ws frame
  scan : Prefix src ws frame head rows
  mapped : RuntimePathStop.pool head src.size rows = .ok pool
  names : refStrings (pool.bytes src) rows.toArray = .ok refs

theorem Rights.fresh (r : Rights src ws refs) : read (emit src ws) = .ok refs := by
  have headers := (tables src.size).replay r.roots (dst := emit src ws)
    (fun s mem => emit_read r.license (r.copied s mem))
  have rows := rowsAt r.scan r.license r.same r.fits (Nat.min_le_left _ _)
  have poolEq := emit_read r.license r.poolCopied
  unfold read
  simp only [emit_size,headers,Bind.bind,Except.bind,r.election,r.table,r.origin,need,
    ↓reduceIte,rows]
  have mapped := r.mapped
  unfold RuntimePathStop.pool at mapped
  revert mapped
  cases uniqueValue r.rows 5 <;> cases uniqueValue r.rows 10 <;>
    simp_all [Bind.bind,Except.bind]
  intro _
  exact r.names

theorem Rights.linked (r : Rights src ws refs) : linkedRead (emit src ws) = .ok refs := by
  have headers := (tables src.size).replay r.roots (dst := emit src ws)
    (fun s mem => emit_read r.license (r.copied s mem))
  have rows := rowsAt r.scan r.license rfl r.sectionFits (Nat.min_le_right _ _)
  simp only [linkedRead,emit_size,headers,r.sectionElection,Bind.bind,Except.bind,
    r.selectedSection,r.linkedPool,r.stringType,need,↓reduceIte,rows]
  simpa only [emit_read r.license r.linkedCopied] using r.linkedNames

end RetagPackage
