import FitRows
import StoredCoordinate
open Patchelf.Elf.ClassView
namespace VersionSupport.Fitting

theorem filter_nonPath (rows : Array (Nat × Nat)) (p : (Nat × Nat) → Bool)
    (nonpath : ∀ r, p r = true → pathTag r.1 = false) :
    (nonPathRows rows).filter p = rows.filter p := by
  unfold nonPathRows
  rw [Array.filter_filter]
  congr 1
  funext r
  cases hp : p r <;> simp [*]

theorem dynamic_nonPath (rows : Array (Nat × Nat)) (tag : Nat) (diagnostic missing : String)
    (h : pathTag tag = false) :
    dynamicValue (nonPathRows rows) tag diagnostic missing = dynamicValue rows tag diagnostic missing := by
  simpa only [nonPathRows,pathTag,DynamicRows.retained,Bool.not_or,bne] using CoordinateReview.retainedCoordinate rows tag diagnostic missing
    (by intro e; simp [e,pathTag] at h) (by intro e; simp [e,pathTag] at h)

end VersionSupport.Fitting
#print axioms VersionSupport.Fitting.dynamic_nonPath
