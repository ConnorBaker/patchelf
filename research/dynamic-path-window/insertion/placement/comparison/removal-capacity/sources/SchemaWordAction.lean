import GapScalarOverlay
namespace ElfDenotation.Growth.FormatSpec.Schema
open ScalarDescriptionProbe GapInsertion

def setWordAfter (pre : Schema) (label : Slot) (rest : Schema) (value : Fin (256^8)) :
    Values (pre ++ (label,8)::rest) → Values (pre ++ (label,8)::rest) :=
  match pre with
  | [] => fun row => (value,row.2)
  | _::xs => fun row => (row.1,setWordAfter xs label rest value row.2)

def atBytes (order : ByteOrder) (schema : Schema) (bytes : Nat → UInt8) (base : Nat) :
    Values schema := interpret order schema (fun i => bytes (base+i.val))

theorem atBytes_congr (order : ByteOrder) (schema : Schema) (base : Nat)
    (same : ∀ j : Fin (rowSize schema), x (base+j.val) = y (base+j.val)) :
    atBytes order schema x base = atBytes order schema y base :=
  congrArg (interpret order schema) (funext same)

theorem atBytes_miss (order : ByteOrder) (schema : Schema) (base off n : Nat) (bytes : Nat → UInt8)
    (gap : base+rowSize schema ≤ off ∨ off+8 ≤ base) :
    atBytes order schema (scalarPut order off n bytes) base = atBytes order schema bytes base := by
  apply atBytes_congr
  intro j
  have miss : ¬(off ≤ base+j.val ∧ base+j.val < off+8) := by have := j.isLt; omega
  rw [scalarPut,dite_eq_right miss]

private theorem at_cons (order : ByteOrder) (slot : Slot) (width : Nat) (rest : Schema)
    (bytes : Nat → UInt8) (base : Nat) :
    atBytes order ((slot,width)::rest) bytes base =
      (scalar order width (fun i => bytes (base+i.val)), atBytes order rest bytes (base+width)) := by
  apply Prod.ext
  · rfl
  · apply congrArg (interpret order rest)
    funext i
    change bytes (base+(width+i.val)) = bytes (base+width+i.val)
    simp only [Nat.add_assoc]

/-- Interpreting the actual 8-byte scalar write computes the typed column update.
    Prefix position is retained, so duplicate slot labels are meaningful. -/
theorem at_scalarPut (order : ByteOrder) (pre : Schema) (label : Slot) (rest : Schema)
    (bytes : Nat → UInt8) (base n : Nat) :
    atBytes order (pre ++ (label,8)::rest) (scalarPut order (base+rowSize pre) n bytes) base =
      setWordAfter pre label rest (UInt64.ofNat n).toFin (atBytes order (pre ++ (label,8)::rest) bytes base) := by
  induction pre generalizing base with
  | nil =>
    simp only [List.nil_append,at_cons,setWordAfter,rowSize,List.map_nil,List.sum_nil,Nat.add_zero]
    apply Prod.ext
    · change scalar order 8 (fun i => scalarPut order base n bytes (base+i.val)) = _
      have word : (fun i : Fin 8 => scalarPut order base n bytes (base+i.val)) =
          (scalar order 8).symm (UInt64.ofNat n).toFin := by
        funext i
        have hit : base ≤ base+i.val ∧ base+i.val < base+8 := by have := i.isLt; omega
        rw [scalarPut,dite_eq_left hit]
        apply congrArg ((scalar64 order).symm (UInt64.ofNat n))
        exact Fin.ext (by simp)
      rw [word,Equiv.apply_symm_apply]
    · apply congrArg (interpret order rest)
      funext i
      simp [scalarPut]
  | cons head pre ih =>
    rcases head with ⟨slot,width⟩
    have pos : base+rowSize ((slot,width)::pre) = base+width+rowSize pre := by
      change base+(width+rowSize pre) = _; omega
    simp only [List.cons_append,at_cons,setWordAfter,pos]
    apply Prod.ext
    · apply congrArg (scalar order width)
      funext i
      have miss : ¬(base+width+rowSize pre ≤ base+i.val ∧ base+i.val < base+width+rowSize pre+8) := by have := i.isLt; omega
      rw [scalarPut,dite_eq_right miss]
    · exact ih (base+width)
end ElfDenotation.Growth.FormatSpec.Schema
