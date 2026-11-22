import Direct
import Model
open Patchelf Elf ClassView StoredNeeded FieldAssignments
namespace DirectField
private def Kept (src out : ByteArray) (s : Span) := Within s src ∧ s.bytes out = s.bytes src

private theorem joined {src out : ByteArray} (same : out.size=src.size) (p a b : Nat) :
    Kept src out ⟨p,a+b⟩ ↔ Kept src out ⟨p,a⟩ ∧ Kept src out ⟨p+a,b⟩ := by
  simp only [Kept,Within,Span.bytes]
  rw [ByteArray.extract_eq_extract_append_extract (a:=out) (p+a) (by omega) (by omega),
      ByteArray.extract_eq_extract_append_extract (a:=src) (p+a) (by omega) (by omega)]
  rw [ByteArray.append_eq_append_iff_of_size_eq_left (by simp [ByteArray.size_extract,same])]
  simp only [Nat.add_assoc]
  grind

/-- The actual merged source obligation preserves every candidate, for arbitrary
overlapping reads and writes including contradictory byte assignments. -/
theorem hold_iff (src out : ByteArray) (ws : Words) (reads : List Span) (s : Span) :
    Holds src out ws (hold reads s) ↔ Holds src out ws (s::reads) := by
  cases reads with
  | nil => rfl
  | cons a rest =>
    simp only [hold]
    split
    · rename_i eq
      have hs : s.pos=a.pos+a.len := (beq_iff_eq.mp eq).symm
      cases s with
      | mk pos len =>
        simp only at hs
        subst pos
        simp only [Holds,List.forall_mem_cons]
        constructor
        · rintro ⟨size,edits,km,kr⟩
          have both := (joined size a.pos a.len len).mp km
          exact ⟨size,edits,both.2,both.1,kr⟩
        · rintro ⟨size,edits,ks,ka,kr⟩
          exact ⟨size,edits,(joined size a.pos a.len len).mpr ⟨ka,ks⟩,kr⟩
    · rfl

theorem hold_license (src : ByteArray) (ws : Words) (reads : List Span) (s : Span) :
    Licensed src ws (hold reads s) ↔ Licensed src ws (s::reads) := by
  simp only [compatible,hold_iff]
end DirectField
