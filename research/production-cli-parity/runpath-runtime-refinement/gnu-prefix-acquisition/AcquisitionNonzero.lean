import SelectedHash
import WPSuccess
namespace ElfDenotation.SelectedHash
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore
open NameOnly.RuntimeCore SharedFormat SharedDocument Replacement.HashCapture Std.WP Lean.Order
set_option experimental.vcgen true
private def originalGNU (count : Nat) (source : Buffer) (base : SharedDocument.Image) : Except String (Option GNU) := do
  match ← readGNUHeader source base with
  | none => return none
  | some (headerOffset,h) =>
    let geometry ← gnuGeometry count source.size base h
    require (geometry.offset == headerOffset) "GNU header/full mapping disagreement"
    let bloom ← readWords64Order base.order source geometry.bloomOffset h.bloomCount.toNat
    let buckets ← readWords32Order base.order source geometry.bucketsOffset h.buckets.toNat
    let chains ← readWords32Order base.order source geometry.chainsOffset geometry.chainCount
    return some ⟨h,bloom,buckets,chains⟩


private theorem agreed {x y : Nat} {u : PUnit}
    (ok : require (x == y) "GNU header/full mapping disagreement" = (Except.ok u : Except String PUnit)) :
    x = y := by
  by_contra no
  simp [require,no] at ok

theorem original_new_eq (bucket : payload.buckets.all (· == 0) = false) :
    originalGNU count source image = .ok (some payload) ↔
    readGNU count source image = .ok (some payload) := by
  constructor
  · intro h
    have spec : Triple (originalGNU count source image) True
        (fun answer => ∀ p, answer = some p → p.buckets.all (· == 0) = false →
          readGNU count source image = .ok (some p)) (fun _ => True) := by
      vcgen [originalGNU,gnuGeometry,requiredAddress,optionalAddress]
      · contradiction
      · have aligned := agreed (by assumption)
        dsimp only at aligned
        clear h bucket
        simp only [Option.some.injEq] at *
        subst_vars
        dsimp only at *
        simp only [readGNU,readGNUPrefix,gnuPayloadGeometry,gnuReadCount,gnuGeometry,
          requiredAddress,optionalAddress,Bind.bind,Except.bind,Pure.pure,Except.pure,
          *, Bool.false_eq_true, ↓reduceIte]
    exact spec.post_of_ok trivial h _ rfl bucket
  · intro h
    have spec : Triple (readGNU count source image) True
        (fun answer => ∀ p, answer = some p → p.buckets.all (· == 0) = false →
          originalGNU count source image = .ok (some p)) (fun _ => True) := by
      vcgen [readGNU,readGNUPrefix,gnuPayloadGeometry,gnuGeometry,requiredAddress,optionalAddress]
      · contradiction
      · have aligned := agreed (by assumption)
        dsimp only at aligned
        clear h bucket
        simp only [Option.some.injEq] at *
        subst_vars
        dsimp only at *
        simp_all only [gnuReadCount, Bool.false_eq_true, ↓reduceIte]
        simp only [originalGNU,gnuGeometry,requiredAddress,optionalAddress,Bind.bind,Except.bind,
          Pure.pure,Except.pure, *]
    exact spec.post_of_ok trivial h _ rfl bucket
end ElfDenotation.SelectedHash
