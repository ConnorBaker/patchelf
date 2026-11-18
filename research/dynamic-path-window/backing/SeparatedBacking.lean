import GrowthRead

namespace ElfDenotation.SeparatedBacking
open Growth

/-- Keep the original prefix, zero-fill to `sink`, and place the edited slice there.
The operation is total; the laws state its source-derived layout conditions. -/
def isolate (original edited : Buffer) (oldStart width sink : Nat) : Buffer :=
  ⟨sink + width, fun i =>
    if i.val < original.size then original.byte i.val
    else if sink ≤ i.val then edited.byte (oldStart + (i.val - sink))
    else 0⟩

@[simp] theorem size : (isolate original edited oldStart width sink).size = sink + width := rfl

theorem original_prefix (placed : original.size ≤ sink) (inside : i < original.size) :
    (isolate original edited oldStart width sink).byte i = original.byte i := by
  have fits : i < sink + width := by omega
  simp [Buffer.byte, isolate, fits, inside]

theorem zero_gap (afterPrefix : original.size ≤ i) (beforeSink : i < sink) :
    (isolate original edited oldStart width sink).byte i = 0 := by
  have fits : i < sink + width := by omega
  have outside : ¬ i < original.size := by omega
  have before : ¬ sink ≤ i := by omega
  simp [Buffer.byte, isolate, fits, outside, before]

theorem moved_slice (placed : original.size ≤ sink) (inside : j < width) :
    (isolate original edited oldStart width sink).byte (sink + j) =
      edited.byte (oldStart + j) := by
  have fits : sink + j < sink + width := by omega
  have outside : ¬ sink + j < original.size := by omega
  simp [Buffer.byte, isolate, fits, outside]

/-- With actual source slice bounds the moved byte is the edited buffer's
bounded byte, rather than its total API's out-of-bounds zero. -/
theorem moved_slice_bytes (placed : original.size ≤ sink)
    (sourceFits : oldStart + width ≤ edited.size) (inside : j < width) :
    (isolate original edited oldStart width sink).byte (sink + j) =
      edited.bytes ⟨oldStart + j, by omega⟩ := by
  rw [moved_slice placed inside]
  simp [Buffer.byte, show oldStart + j < edited.size by omega]

end ElfDenotation.SeparatedBacking
