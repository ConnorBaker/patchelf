import Patchelf.Elf.ClassDynamicFlags
import Init.Data.UInt.Bitwise
namespace Patchelf.Research.Nodeflib
open Patchelf.Elf ClassView

theorem untouched (rows : Array (Nat × Nat)) (positions : List Nat)
    (j : Nat) (row : Nat × Nat) (hj : rows[j]? = some row)
    (away : ∀ i ∈ positions, i ≠ j) :
    (noDefaultRows rows positions)[j]? = some row := by
  induction positions generalizing rows with
  | nil => exact hj
  | cons i rest ih =>
    simp only [noDefaultRows, List.foldl_cons]
    apply ih
    · split <;> rename_i h
      · simpa [Array.set!_eq_setIfInBounds,
          Array.getElem?_setIfInBounds_ne (away i (by simp))] using hj
      · rw [Array.getElem?_push]
        have hne : j ≠ rows.size := by
          intro heq
          subst j
          simp at hj
        simpa [hne] using hj
    · intro k hk
      exact away k (by simp [hk])

def enabled (v : Nat) := (DynamicSection.noDefaultLibFlags v.toUInt64).toNat

theorem one_flag_positions (a x b : Nat) :
    flagPositions #[(1,a),(0x6ffffffb,x),(14,b)]
      (fun r => r.1 == DynTag.flags1.encodeU64.toNat) = [1] := by
  unfold flagPositions
  rw [show Array.range (#[(1,a),(0x6ffffffb,x),(14,b)]).size = #[0,1,2] by rfl]
  simp [Array.findIdx, Array.findIdx?, Array.findIdx?.loop,
    show DynTag.flags1.encodeU64.toNat = 0x6ffffffb by decide] <;> decide

theorem one_flag_update (a x b : Nat) :
    noDefaultRows #[(1,a),(0x6ffffffb,x),(14,b)] [1] =
      #[(1,a),(0x6ffffffb,enabled x),(14,b)] := by rfl

theorem endpoints_positions (a x middle y b : Nat) :
    flagPositions #[(1,a),(0x6ffffffb,x),(0x6ffffffb,middle),(0x6ffffffb,y),(14,b)]
      (fun r => r.1 == DynTag.flags1.encodeU64.toNat) = [1,3] := by
  unfold flagPositions
  rw [show Array.range (#[(1,a),(0x6ffffffb,x),(0x6ffffffb,middle),(0x6ffffffb,y),(14,b)]).size = #[0,1,2,3,4] by rfl]
  simp [Array.findIdx, Array.findIdx?, Array.findIdx?.loop,
    show DynTag.flags1.encodeU64.toNat = 0x6ffffffb by decide] <;> decide

theorem endpoints_update (a x middle y b : Nat) :
    noDefaultRows #[(1,a),(0x6ffffffb,x),(0x6ffffffb,middle),(0x6ffffffb,y),(14,b)] [1,3] =
      #[(1,a),(0x6ffffffb,enabled x),(0x6ffffffb,middle),(0x6ffffffb,enabled y),(14,b)] := by rfl

theorem absent_append (a b : Nat) :
    noDefaultRows #[(1,a),(14,b)]
      (flagPositions #[(1,a),(14,b)] (fun r => r.1 == DynTag.flags1.encodeU64.toNat)) =
      #[(1,a),(14,b),(0x6ffffffb,0x800)] := by
  have h : flagPositions #[(1,a),(14,b)] (fun r => r.1 == DynTag.flags1.encodeU64.toNat) = [2] := by
    unfold flagPositions
    rw [show Array.range (#[(1,a),(14,b)]).size = #[0,1] by rfl]
    simp [Array.findIdx, Array.findIdx?, Array.findIdx?.loop,
      show DynTag.flags1.encodeU64.toNat = 0x6ffffffb by decide] <;> decide
  rw [h]
  rfl
/-- Specialize the exact writer update to rows decoded by the ordinary byte reader. -/
theorem decoded_endpoints (f : Format) (src : ByteArray) (span : Span)
    (a x middle y b : Nat)
    (h : f.rows src span = .ok #[(1,a),(0x6ffffffb,x),(0x6ffffffb,middle),(0x6ffffffb,y),(14,b)]) :
    (f.rows src span).map (fun rows => noDefaultRows rows
      (flagPositions rows (fun r => r.1 == DynTag.flags1.encodeU64.toNat))) =
      .ok #[(1,a),(0x6ffffffb,enabled x),(0x6ffffffb,middle),(0x6ffffffb,enabled y),(14,b)] := by
  rw [h]
  change Except.ok _ = Except.ok _
  dsimp only
  rw [endpoints_positions]
  exact congrArg Except.ok (endpoints_update a x middle y b)

theorem enabled_idempotent (x : Nat) : enabled (enabled x) = enabled x := by
  simp [enabled, DynamicSection.noDefaultLibFlags, UInt64.or_assoc]

theorem enabled_endpoints_noop (a x middle y b : Nat) :
    noDefaultRows #[(1,a),(0x6ffffffb,enabled x),(0x6ffffffb,middle),(0x6ffffffb,enabled y),(14,b)] [1,3] =
      #[(1,a),(0x6ffffffb,enabled x),(0x6ffffffb,middle),(0x6ffffffb,enabled y),(14,b)] := by
  rw [endpoints_update, enabled_idempotent, enabled_idempotent]

/-- Nat values are truncated to UInt64, exactly as in the actual writer. -/
theorem oversized_truncates : enabled (2^64 + 1) = 2049 := by decide

theorem oversized_not_nat_or : enabled (2^64 + 1) ≠ ((2^64 + 1) ||| 2048) := by decide

/-- Setting all duplicates would incorrectly modify the deliberately opaque middle row. -/
theorem all_rows_is_stronger :
    noDefaultRows #[(0x6ffffffb,0),(0x6ffffffb,0),(0x6ffffffb,0)] [0,2] ≠
      noDefaultRows #[(0x6ffffffb,0),(0x6ffffffb,0),(0x6ffffffb,0)] [0,1,2] := by decide

#print axioms untouched
#print axioms one_flag_positions
#print axioms one_flag_update
#print axioms endpoints_positions
#print axioms endpoints_update
#print axioms absent_append
#print axioms decoded_endpoints
#print axioms enabled_idempotent
#print axioms enabled_endpoints_noop
#print axioms oversized_truncates
#print axioms oversized_not_nat_or
#print axioms all_rows_is_stronger
end Patchelf.Research.Nodeflib
