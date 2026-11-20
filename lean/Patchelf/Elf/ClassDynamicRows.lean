module
public import Patchelf.Elf.StoredNeeded
@[expose] public section
namespace Patchelf.Elf.ClassView.DynamicRows

/-- A table is elected in the source; its own first NULL is part of its span. -/
structure Table where
  span : Span
  rows : Array (Nat × Nat)

def retained (r : Nat × Nat) : Bool := r.1 != 15 && r.1 != 29

/-- The original stable compaction policy, including slot-relative MIPS values.
Every copied record and the residual NULL comes from this table's source. -/
def assignments (src : ByteArray) (f : Format) (table : Table) : Except String StoredNeeded.Words := do
  let mut words := []
  let mut keep := 0
  for (row,i) in table.rows.zipIdx do
    if !retained row then continue
    let origin :=  table.span.pos+i*f.dynamic.size
    let into := table.span.pos+keep*f.dynamic.size
    let mut bytes := (Span.mk origin f.dynamic.size).bytes src
    if keep != i && row.1 == 0x70000035 then
      bytes ← f.put bytes f.dynamic 0 .value ((row.2+(i-keep)*f.dynamic.size) % 256^f.word)
    words := (⟨into,f.dynamic.size⟩,bytes)::words
    keep := keep+1
  words := (⟨table.span.pos+keep*f.dynamic.size,f.dynamic.size⟩,
    (Span.mk (table.span.pos+table.rows.size*f.dynamic.size) f.dynamic.size).bytes src)::words
  words := (⟨table.span.pos+(keep+1)*f.dynamic.size,(table.rows.size-keep)*f.dynamic.size⟩,
    ByteArray.mk (Array.replicate ((table.rows.size-keep)*f.dynamic.size) 0))::words
  return words

/-- Finite byte equations, including agreement of overlapping table copies. -/
def write (src : ByteArray) (words : StoredNeeded.Words) (reads : List Span) : Except String ByteArray := do
  if _ : StoredNeeded.Licensed src words reads then return StoredNeeded.emit src words
  else throw "dynamic compaction conflicts with an elected source read"

theorem write_useful (license : StoredNeeded.Licensed src words reads) :
    write src words reads = .ok (StoredNeeded.emit src words) := by
  simp [write,license,pure,Except.pure]

theorem written (license : StoredNeeded.Licensed src words reads) (member : (span,bytes) ∈ words) :
    span.bytes (StoredNeeded.emit src words) = bytes := StoredNeeded.emit_word license member

theorem preserved (license : StoredNeeded.Licensed src words reads) (member : span ∈ reads) :
    span.bytes (StoredNeeded.emit src words) = span.bytes src := StoredNeeded.emit_read license member

@[simp] theorem write_empty : write src [] [] = .ok src := by
  simp [write,StoredNeeded.Licensed,StoredNeeded.emit,pure,Except.pure]
end Patchelf.Elf.ClassView.DynamicRows
