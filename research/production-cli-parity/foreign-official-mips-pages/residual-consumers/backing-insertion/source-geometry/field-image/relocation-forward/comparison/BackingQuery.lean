import Patchelf.Elf.ClassPlacement
namespace Patchelf.Research.MipsGrowth
open Elf ClassView
private def covered (p : Slot → Nat) (a n : Nat) : Bool :=
  a ≥ p .address && a+n ≤ p .address+min (p .fileSize) (p .memorySize)
/-- Query-specific source/planned fields; unrelated LOAD offsets may change. -/
def QueryFields (p q : Slot → Nat) (oldSize newSize a n : Nat) : Prop :=
  p .kind = q .kind ∧
  covered p a n = covered q a n ∧
  (Span.mk a n).overlaps ⟨p .address,p .memorySize⟩ =
    (Span.mk a n).overlaps ⟨q .address,q .memorySize⟩ ∧
  (covered p a n = true → p .offset+a-p .address = q .offset+a-q .address) ∧
  (covered p a n = true → (Span.mk (p .offset+a-p .address) n).within oldSize = true) ∧
  (covered p a n = true → (Span.mk (q .offset+a-q .address) n).within newSize = true)
instance (p q : Slot → Nat) (oldSize newSize a n : Nat) :
    Decidable (QueryFields p q oldSize newSize a n) := by unfold QueryFields; infer_instance

theorem backing_query (v w : View) (p q : Nat → Slot → Nat) (oldSize newSize a n : Nat)
    (count : v.segments.size = w.segments.size)
    (fields : ∀ i < v.segments.size, QueryFields (p i) (q i) oldSize newSize a n) :
    v.backingWith oldSize p a n = w.backingWith newSize q a n := by
  have bindSame {α β : Type} {x y : Except String α} (k : α → Except String β)
      (eq : x = y) : (x >>= k) = (y >>= k) := congrArg (· >>= k) eq
  unfold View.backingWith
  apply bindSame
  rw [←count]
  rw [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.forIn_eq_forIn_range']
  apply List.forIn'_congr rfl rfl
  intro i hi acc
  obtain ⟨kind,cov,over,origin,old,new⟩ := fields i (by simpa using hi)
  change _ = _
  simp only [kind,←over]
  by_cases own : covered (p i) a n = true
  · have off := origin own
    have old := old own
    have new := new own
    have old' : (Span.mk (q i .offset+a-q i .address) n).within oldSize = true := by simpa only [←off] using old
    simp only [covered] at own
    simp only [covered] at cov
    simp only [←cov,own,ite_true,off,old',new]
  · simp only [covered] at own
    simp only [covered] at cov
    simp only [←cov,own,ite_false,Bool.false_eq_true]
end Patchelf.Research.MipsGrowth
