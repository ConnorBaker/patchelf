import TypedTables
import TypedDynamic
namespace Patchelf.Research.ProductionInsertion
open Elf Elf.ClassView TypedTables

/-- The public source gate requires two literal zero-valued terminators. In
particular the following physical row really restores the typed old stop. -/
theorem spare_rows (src : ByteArray) (table : Span) (n : Nat)
    (spare : native.checkSpare src table n = .ok ()) :
    Decode.decodeDynEntry src (table.pos+(n+1)*16) = Decode.decodeDynEntry src (table.pos+n*16) := by
  let f := native
  let fld := fun i k => f.field src f.dynamic (table.pos+i*f.dynamic.size) k
  have checked : ((decide (n+1 < table.len/f.dynamic.size) && fld n .tag == 0 && fld n .value == 0 &&
    fld (n+1) .tag == 0 && fld (n+1) .value == 0) = true) := by
    unfold Format.checkSpare need at spare
    dsimp only at spare
    split at spare
    · assumption
    · contradiction
  simp only [Bool.and_eq_true,beq_iff_eq] at checked
  obtain ⟨⟨⟨⟨_,a⟩,b⟩,c⟩,d⟩ := checked
  have row (j : Nat) (tag : fld j .tag = 0) (value : fld j .value = 0) :
      Decode.decodeDynEntry src (table.pos+j*16) = ⟨.null,0⟩ := by
    change f.read src (table.pos+j*16) 8 = 0 at tag
    change f.read src (table.pos+j*16+8) 8 = 0 at value
    rw [show f = native from rfl,read64] at tag value
    exact TypedDynamic.row_words _ _ _ (UInt64.toNat.inj tag) (UInt64.toNat.inj value)
  exact (row (n+1) c d).trans (row n a b).symm

end Patchelf.Research.ProductionInsertion
