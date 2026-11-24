import Slot
import SourceSelect
open Editor Header Dynamic FileReading Fit
open private fittingAction from Slot
set_option linter.unusedSimpArgs false
namespace OldSource
theorem outward {src old dep : ByteArray} {text : String} (rev : Bool)
    (literal : text.startsWith "@" = false) (head : Header.check src = .ok ())
    (roots : pathNames? src true = .ok (some (ordered rev dep old)))
    (different : old ≠ text.toUTF8) (cache : cacheMarker src = false)
    (fit : (FitPath.fitting src text.toUTF8 (ordered rev dep old)).map Subtype.val = some ws) :
    (Fit.qualifiedAction rev src text).map Subtype.val = .ok (emit src ws) := by
  obtain ⟨x,found,value⟩ := Option.map_eq_some_iff.mp fit
  cases x with | mk w prop =>
    change w = ws at value
    subst ws
    have diff : old ≠ text.toByteArray := different
    cases rev <;> simp [ordered] at roots found ⊢ <;>
      simp [Fit.qualifiedAction,fittingAction,FitPath.got head,FitPath.got roots,ordered,verified,diff,different,literal,cache,
        found,bind,Option.bind,pure,Except.map]
end OldSource
