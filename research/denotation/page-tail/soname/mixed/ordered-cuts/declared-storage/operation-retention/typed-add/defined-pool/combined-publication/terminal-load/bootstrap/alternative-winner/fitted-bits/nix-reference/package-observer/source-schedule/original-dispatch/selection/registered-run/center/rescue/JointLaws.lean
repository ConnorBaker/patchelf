import PriorChoice
open Patchelf Elf ClassView CLI StoredNeeded

theorem jointBelow (h : va < 31) : windowChoice va mask key src raw tpl spans = none := by
  simp only [windowChoice,SourceWindow.windowStart,if_neg (Nat.not_le.mpr h)]
  rfl
theorem jointAbove (h : 31 ≤ va) : windowChoice va mask key src raw tpl spans =
    (Prior.windowChoice va mask key src raw tpl spans <|> some none) := by
  simp only [windowChoice,SourceWindow.windowStart,if_pos h,Prior.windowChoice]
  rfl
theorem priorHit (h : 31 ≤ va) (hit : Prior.windowChoice va mask key src raw tpl spans = some x) :
    windowChoice va mask key src raw tpl spans = some x := by rw [jointAbove h,hit]; rfl
theorem priorDeclined (h : 31 ≤ va) (declined : Prior.windowChoice va mask key src raw (emit src ws) spans = none) :
    storedOffer src raw ws frame spans (windowChoice va mask key) = DynamicRows.write src ws frame := by
  simp [jointAbove h,declined,storedOffer]
theorem priorWritten (h : 31 ≤ va)
    (hit : storedOffer src raw ws frame spans (Prior.windowChoice va mask key) = .ok out) :
    storedOffer src raw ws frame spans (windowChoice va mask key) = .ok out := by
  cases prior : Prior.windowChoice va mask key src raw (emit src ws) spans with
  | none => simp [storedOffer,prior,throw] at hit
  | some x => simpa only [storedOffer,priorHit h prior,prior] using hit
#print axioms priorWritten
