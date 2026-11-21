import Patchelf.CLI.Flags
open Patchelf.Elf
open Patchelf.Elf.ClassView
namespace FlagEquations

/-- The old and new class writers agree at every supplied index, even for arbitrary position lists. -/
theorem words (rows : Array (Nat × Nat)) (positions : List Nat) :
    noDefaultRows rows positions = positions.foldl (fun out i =>
      match out[i]? with
      | some (tag,value) => out.set! i (tag,(DynamicSection.noDefaultLibFlags value.toUInt64).toNat)
      | none => out.push (DynTag.flags1.encodeU64.toNat,0x800)) rows := rfl

/-- Both snapshots select the same continuation, including the same original optional value. -/
theorem dispatch {α β γ : Type} (rows : Array α) (p : α → Bool) (value : α → β)
    (shared : γ) (single : Option Nat → Option β → γ) :
    (if (flagPositions rows p).length > 1 then shared else
      let i := rows.findIdx? p
      single i ((i.bind (rows[·]?)).map value)) =
    (if let [pos] := flagPositions rows p then
      single (Option.guard (· < rows.size) pos) (rows[pos]?.map value) else shared) := by
  simp only [flagPositions]
  generalize h : ((Array.range rows.size).findRev? (fun i => (rows[i]?).any p)).getD (rows.findIdx p) = last
  clear h
  by_cases eq : rows.findIdx p = last
  · rw [← eq]
    simp only [List.eraseDups_cons, List.filter_cons, beq_self_eq_true, Bool.not_true,
      List.filter_nil]
    rw [Array.findIdx?_eq_guard_findIdx_lt]
    by_cases h : rows.findIdx p < rows.size <;> simp [Option.guard, h]
  · have diff : (last == rows.findIdx p) = false := beq_eq_false_iff_ne.mpr (Ne.symm eq)
    simp [List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop, diff]
end FlagEquations
