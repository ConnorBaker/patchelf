import Patchelf.Elf.ClassPlacement
open Patchelf.Elf ClassView
namespace Patchelf.Research.FieldFusion
set_option maxRecDepth 4096

theorem apply_push (p : PlacementWrites) (f : Format) (source start : ByteArray)
    (w : PlacementWrite) :
    ({p with writes := p.writes.push w} : PlacementWrites).apply f source start =
    (do let out ← p.apply f source start
        match w with
        | .word schema base slot value => f.put out schema base slot value
        | .copy s d n => pure (source.copySlice s out d n)) := by
  cases w <;> simp [PlacementWrites.apply, List.foldlM_append] <;> rfl

theorem word_step (p : PlacementWrites) (f : Format) (source start current : ByteArray)
    (schema : Schema) (base : Nat) (slot : Slot) (value : Nat)
    (run : p.apply f source start = .ok current) (size : p.size = current.size) :
    (do let next ← p.word schema base slot value
        next.apply f source start) = f.put current schema base slot value := by
  by_cases h : ((schema.locate slot base).len > 0 &&
      (schema.locate slot base).within current.size && value < 256^(schema.locate slot base).len) = true
  · simp only [PlacementWrites.word, size, h, ↓reduceIte, pure_bind]
    rw [← size, apply_push, run]
    rfl
  · simp [PlacementWrites.word, size, h, Format.put]
    rfl

theorem copy_step (p : PlacementWrites) (f : Format) (source start current : ByteArray)
    (s d n : Nat) (run : p.apply f source start = .ok current) :
    (p.copy source.size s d n).apply f source start = .ok (source.copySlice s current d n) := by
  change ({p with writes := p.writes.push (.copy s d n)} : PlacementWrites).apply f source start = _
  rw [apply_push, run]
  rfl

theorem copy_size (source current : ByteArray) (s d n : Nat) :
    (source.copySlice s current d n).size =
      min d current.size + min n (source.size-s) + (current.size-(d+min n (source.size-s))) := by
  rw [ByteArray.copySlice_eq_append]
  simp only [ByteArray.size_append, ByteArray.size_extract]
  simp only [ByteArray.size]
  omega

theorem copy_tracks_size (p : PlacementWrites) (source current : ByteArray)
    (s d n : Nat) (size : p.size = current.size) :
    (p.copy source.size s d n).size = (source.copySlice s current d n).size := by
  rw [copy_size]
  simp only [PlacementWrites.copy, size]

/-- The scalar callback at the actual source-selected symbol owner. No claim
    that an arbitrary target word is a valid source owner is required. -/
theorem owner_step (v : View) (source start current : ByteArray)
    (p : PlacementWrites) (base : Nat) (m : Move)
    (run : p.apply v.format source start = .ok current) (size : p.size = current.size) :
    (do let next ← p.word v.format.symbol base .value m.addr
        next.apply v.format source start) =
      v.format.put current v.format.symbol base .value m.addr :=
  word_step p v.format source start current v.format.symbol base .value m.addr run size

#print axioms word_step
end Patchelf.Research.FieldFusion
