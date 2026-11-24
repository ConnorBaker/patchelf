import Enriched
open Editor Header Dynamic
open private qualifyNamed from SlotBefore
open private enrichedNamed from Enriched
namespace Fit.Before
private theorem pushMap (f : β → γ) (x : Except ε α) (k : α → Except ε β) :
    Except.map f (x >>= k) = (x >>= fun a => Except.map f (k a)) := by cases x <;> rfl

theorem sourceValues (rev : Bool) (src : ByteArray) (text : String) :
    (qualifiedAction rev src text).map Subtype.val = (enhanced rev src text).map Subtype.val := by
  simp only [qualifiedAction,enhanced,qualifyNamed,enrichedNamed,pushMap,bind_assoc,pure_bind]
  rfl

theorem allPrevious (rev : Bool) (src : ByteArray) (text : String) {x : {out // WriteFact rev src out text ∧ OrderedPublished rev src out text}} (positive : qualifiedAction rev src text = .ok x) :
    (Fit.qualifiedAction rev src text).map Subtype.val = .ok x.val := by
  have before := sourceValues rev src text
  rw [positive] at before
  cases h : enhanced rev src text with
  | error e => rw [h] at before; contradiction
  | ok value =>
    rw [h] at before
    change Except.ok (ε := String) x.val = .ok value.val at before
    exact value.property.trans (congrArg Except.ok (Except.ok.inj before).symm)
end Fit.Before
