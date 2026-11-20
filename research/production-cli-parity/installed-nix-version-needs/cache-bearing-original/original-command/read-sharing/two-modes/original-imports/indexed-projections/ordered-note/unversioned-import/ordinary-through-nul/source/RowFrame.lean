import SonameProjection
open Patchelf.Elf ClassView StoredNeeded
namespace OrdinaryFitting.SourceClass.Names

/-- All row words are read inside the original declared table, up to the original terminator. -/
theorem sameRows (f : Format) (area : Span) (lic : Licensed src ws [area]) :
    f.rows (emit src ws) area = f.rows src area := by
  have fit := (lic.2 area (by simp)).1
  have kept := emit_read (s:=area) lic (by simp)
  have word (i : Nat) (lt : i < area.len/f.dynamic.size) (s : Slot) :
      f.field (emit src ws) f.dynamic (area.pos+i*f.dynamic.size) s =
      f.field src f.dynamic (area.pos+i*f.dynamic.size) s := by
    apply Format.read_congr
    intro j hj
    have b := f.dynamic.locate_bounds (area.pos+i*f.dynamic.size) s
    have cap := Nat.mul_le_of_le_div _ _ _ (Nat.succ_le_of_lt lt)
    rw [Nat.succ_mul] at cap
    let loc := f.dynamic.locate s (area.pos+i*f.dynamic.size)
    have ge : area.pos ≤ loc.pos+j := by dsimp [loc]; omega
    have less : loc.pos+j-area.pos < area.len := by dsimp [loc]; omega
    simpa only [Nat.add_sub_of_le ge] using area.byte_congr kept fit (emit_size ..) _ less
  unfold Format.rows
  simp only [emit_size,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,Nat.sub_zero,Nat.div_one]
  split <;> simp only [pure_bind]
  all_goals first | rfl | skip
  all_goals
    apply congrArg (fun x => x >>= _)
    apply List.forIn'_congr rfl rfl
    intro i member acc
    have lt : i < area.len/f.dynamic.size := by simpa using member
    simp only [word i lt]
end OrdinaryFitting.SourceClass.Names
