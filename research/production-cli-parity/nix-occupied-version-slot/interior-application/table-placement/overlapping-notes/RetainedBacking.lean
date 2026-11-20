import LiveNameInfix

open Patchelf.Elf.ClassView

/-- Any file-backed observation retaining this substring conflicts with an
    operation that removes every file occurrence, even when its backing moves. -/
theorem retained_backing_conflicts_with_erasure (src dst key : ByteArray) (before after : Span)
    (present : key.data.toList <:+: (before.bytes src).data.toList)
    (removed : ¬ key.data.toList <:+: dst.data.toList) :
    after.bytes dst ≠ before.bytes src := by
  intro same
  rw [← same] at present
  exact removed (present.trans (LiveNameInfix.extract_infix _ _ _))

#print axioms retained_backing_conflicts_with_erasure
