import SharedLoadGeometry
import Mathlib.Data.List.Basic
import SelectedHash
import WPSuccess
namespace ElfDenotation.SharedLoadGeometry
open Growth Growth.FormatSpec NameOnly.RuntimeCore

private theorem unique_eq {xs : List Nat} :
    uniqueOffset xs = .ok off ↔ xs = [off] := by
  cases xs with
  | nil => simp [uniqueOffset]
  | cons x xs => cases xs <;> simp [uniqueOffset]

private theorem narrower (ps : List Program) (address : Nat) (smaller : small ≤ large) :
    (mappingOffsets ps address large).Sublist (mappingOffsets ps address small) := by
  apply List.Sublist.map
  apply List.monotone_filter_right
  intro p ok
  simp only [candidate,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok ⊢
  exact ⟨ok.1,by omega⟩

/-- The two successful ends force the same unique affine mapping at every intermediate width. -/
theorem mapped_between (ps : List Program) (a : Nat) (left : lo ≤ w) (right : w ≤ hi)
    (short : mapped (segments ps) a lo = .ok start) (long : mapped (segments ps) a hi = .ok stop) :
    mapped (segments ps) a w = .ok start := by
  rw [mapped_offsets,unique_eq] at short long ⊢
  have x := narrower ps a left
  have y := narrower ps a right
  rw [short] at x
  rw [long] at y
  exact x.eq_of_length_le (by simpa using y.length_le)
end ElfDenotation.SharedLoadGeometry

namespace ElfDenotation.SelectedHash
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles NameOnly.RuntimeCore
open SharedDocument Replacement.HashCapture Std.WP Lean.Order
set_option experimental.vcgen true

private theorem header_mapped (read : headerOffset size image tag 16 = .ok (some start))
    (selected : selector image.dynamic.rows tag = .ok (some a)) :
    mapped (segments image.programs) a 16 = .ok start := by
  have spec : Triple (headerOffset size image tag 16) True
      (fun r => ∀ s, r = some s → mapped (segments image.programs) a 16 = .ok s) (fun _ => True) := by
    vcgen [headerOffset,optionalAddress]
    all_goals simp_all
  exact spec.post_of_ok trivial read _ rfl

theorem prefix_of_geometry (headRead : headerOffset size image 0x6ffffef5 16 = .ok (some start))
    (read : gnuGeometry count size image h = .ok g) (same : g.offset = start) :
    ∃ prefixGeometry, gnuGeometry h.first.toNat size image h = .ok prefixGeometry ∧
      prefixGeometry.offset = start := by
  have spec : Triple (gnuGeometry count size image h) True
      (fun g => g.offset = start → ∃ pg, gnuGeometry h.first.toNat size image h = .ok pg ∧
        pg.offset = start) (fun _ => True) := by
    vcgen [gnuGeometry,requiredAddress,optionalAddress]
    rename_i firstUnit first shiftUnit shift bloomUnit bloom choice picked pickedEq full boundUnit checked origin
    change offset = start at origin
    subst offset
    let w := 16 + h.bloomCount.toNat*8 + h.buckets.toNat*4
    have small := header_mapped headRead (picked.trans (congrArg Except.ok pickedEq))
    have middle := SharedLoadGeometry.mapped_between image.programs address
      (show 16 ≤ w by dsimp [w]; omega) (show w ≤ w + (count-h.first.toNat)*4 by omega) small full
    have bound : start+(w+(count-h.first.toNat)*4) ≤ size := by
      by_contra bad
      change require (decide (start+(w+(count-h.first.toNat)*4) ≤ size)) _ = _ at checked
      simp [require,bad] at checked
    have within : start+w ≤ size := by omega
    dsimp only [w] at middle within
    simp only [gnuGeometry,requiredAddress,optionalAddress,Nat.sub_self,Nat.zero_mul,Nat.add_zero,
      decide_true, Nat.le_refl, shift,bloom,picked,pickedEq,middle,decide_eq_true within,
      Bind.bind,Except.bind,Pure.pure,Except.pure]
    simp [require,Pure.pure,Except.pure]
  exact spec.post_of_ok trivial read same
end ElfDenotation.SelectedHash
