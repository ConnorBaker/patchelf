import Patchelf.Elf.StoredRunpathReader
open Patchelf.Elf Patchelf.Elf.ClassView
namespace GoldCapacity
variable {pool : StringTable} {offset : Nat} {text bytes src dst : ByteArray}
variable {row : Nat × Nat} {tag : Nat} {outer word : Span} {f : Format}

/-- Production bounded C-string lookup includes an in-pool terminator. -/
theorem lookup_room (found : pool.lookup offset = some text) :
    offset + text.size < pool.bytes.size := by
  have stop := (StringTable.lookup_window found).1
  obtain ⟨bound,_⟩ := getElem?_eq_some_iff.mp stop
  exact bound

/-- The very same dynamic-string leaf used by linked and runtime readers. -/
theorem readRef_room (read : readRef bytes row = .ok (tag,text)) :
    row.2 + text.size < bytes.size := by
  unfold readRef at read
  cases found : (StringTable.mk bytes).lookup row.2 with
  | none => simp [found] at read
  | some name =>
    simp [found] at read
    obtain ⟨rfl,rfl⟩ := read
    exact lookup_room found

/-- An opaque object observation fixes an enclosed actual DYNAMIC scalar.
This uses the production header-row scalar interpretation, not a new codec. -/
theorem enclosed_scalar (same : outer.bytes dst = outer.bytes src)
    (left : outer.pos ≤ word.pos)
    (right : word.pos + word.len ≤ outer.pos + outer.len) :
    StoredRunpath.scalarAt f dst word = StoredRunpath.scalarAt f src word := by
  unfold StoredRunpath.scalarAt
  rw [StoredRunpath.span_bytes_inside dst outer word left right,
    StoredRunpath.span_bytes_inside src outer word left right,same]

/-- Conditional co-location obstruction; moving DYNAMIC is not excluded. -/
theorem coLocated_impossible
    (same : outer.bytes dst = outer.bytes src)
    (left : outer.pos ≤ word.pos)
    (right : word.pos + word.len ≤ outer.pos + outer.len)
    (oldSize : StoredRunpath.scalarAt f src word = 228)
    (bounded : bytes.size ≤ StoredRunpath.scalarAt f dst word)
    (long : 228 ≤ text.size)
    (read : readRef bytes row = .ok (tag,text)) : False := by
  have size := enclosed_scalar (f := f) same left right
  have room := readRef_room read
  omega
end GoldCapacity

namespace GoldCapacity
/-- Applies directly to the file-backed pool consumed by refStrings. -/
theorem bounded_pool_cannot_read (pool : Span) (dst text : ByteArray) (row : Nat × Nat)
    (cap : pool.len ≤ 228) (long : 228 ≤ text.size) :
    readRef (pool.bytes dst) row ≠ .ok (tag,text) := by
  intro read
  have room := readRef_room read
  have bound : (pool.bytes dst).size ≤ pool.len := by
    simp only [Span.bytes,ByteArray.size_extract]; omega
  omega
end GoldCapacity

namespace GoldCapacity
/-- Gold's full nominal _DYNAMIC object encloses its entire STRSZ word. -/
theorem gold_coLocated (src dst bytes text : ByteArray) (row : Nat × Nat)
    (same : (Span.mk 64872 544).bytes dst = (Span.mk 64872 544).bytes src)
    (old : StoredRunpath.scalarAt ⟨true,false⟩ src ⟨65072,8⟩ = 228)
    (bounded : bytes.size ≤ StoredRunpath.scalarAt ⟨true,false⟩ dst ⟨65072,8⟩)
    (long : text.size = 239) : readRef bytes row ≠ .ok (tag,text) := by
  intro read
  exact coLocated_impossible same (by decide) (by decide) old bounded (by omega) read
end GoldCapacity
