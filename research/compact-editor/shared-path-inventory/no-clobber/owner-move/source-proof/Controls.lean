import Frame
open Editor.Header

-- The second assignment overlaps an earlier one. Both overlaps keep the original byte.
example : preserves ⟨#[1,2]⟩ [⟨0,2⟩] [(1,⟨#[2,3]⟩),(1,⟨#[2]⟩)] = true := by decide +kernel
example : preserves ⟨#[1,2]⟩ [⟨0,2⟩] [(1,⟨#[9]⟩)] = false := by decide +kernel

-- Without a source bound, copySlice clamps the distant assignment to EOF.
example : let src : ByteArray := ⟨#[1]⟩; let a : Area := ⟨1,1⟩; let ws : Writes := [(100,⟨#[9]⟩)]
  preserves src [a] ws = true ∧ a.bytes (emit src ws) ≠ a.bytes src := by decide +kernel
