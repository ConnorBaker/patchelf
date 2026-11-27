import IndependentPath

namespace IndependentSet

/-- The ordinary SET branch keeps every result of the selected editor.
    Explicit SET can also realize the requested path after retiring its cache. -/
def set? (src path : ByteArray) (force allowFallback : Bool) : Option ByteArray :=
  (ElfTheory.Addition.setPath? src path force).orElse fun _ =>
    if allowFallback then (IndependentPath.set? src path force).map Subtype.val else none

theorem first (old : ElfTheory.Addition.setPath? src path force = some out) :
    set? src path force allowFallback = some out := by simp [set?,old]

theorem explicit (old : ElfTheory.Addition.setPath? src path force = none) :
    set? src path force true = (IndependentPath.set? src path force).map Subtype.val := by simp [set?,old]

end IndependentSet
