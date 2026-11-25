import Editor.Header
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Order.Interval.Set.Defs

open Editor.Header

/-- On one elected file-backed interval, virtual-to-file translation has an inverse. -/
def translation (row : Entry) (lo hi : ℤ) : PartialEquiv ℤ ℤ :=
  (Equiv.addRight ((row.file.pos : ℤ) - row.va)).toPartialEquiv.restr (Set.Ico lo hi)

/-- Two virtual subscribers to one file byte rule out a single partial equivalence. -/
theorem noJointInverse (e : PartialEquiv ℤ ℤ) (a b pos : ℤ) (different : a ≠ b)
    (ha : a ∈ e.source) (hb : b ∈ e.source) (first : e a = pos) : e b ≠ pos :=
  fun second => different (e.injOn ha hb (first.trans second.symm))
