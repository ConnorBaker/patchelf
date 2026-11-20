import Compatibility
open Patchelf.Elf ClassView MappedPathSet
namespace Independent

private theorem optional {P : ByteArray → α → Prop}
    (f : (t : ByteArray) → Except String {x : α // P t x}) (g : ByteArray → Except String α)
    (h : ∀ t, Subtype.val <$> f t = g t) (request : Option ByteArray) :
    ((do
      guard request.isSome
      let slot ← (f (request.getD .empty)).toOption
      return slot.val) : Option α) = (do let text ← request; (g text).toOption) := by
  cases request with
  | none => rfl
  | some text =>
    change (do let slot ← (f text).toOption; pure slot.val) = (g text).toOption
    rw [←h text]
    cases f text <;> rfl

/-- Compare the two noncanonical section branches at the actual optional-request boundary. -/
theorem projectedRequest (src : ByteArray) (area : Span) (i : Nat) (old : ByteArray)
    (request : Option ByteArray) :
    ((do
      guard request.isSome
      let slot ← (versionSlotFrom src area i old (request.getD .empty)).toOption
      return slot.val) : Option (VersionSlot src)) =
    (do
      let text ← request
      (priorSlot src area i old text).toOption) := by
  exact optional (versionSlotFrom src area i old) (priorSlot src area i old)
    (MappedPathSet.compare src area i old) request

#print axioms projectedRequest
end Independent
