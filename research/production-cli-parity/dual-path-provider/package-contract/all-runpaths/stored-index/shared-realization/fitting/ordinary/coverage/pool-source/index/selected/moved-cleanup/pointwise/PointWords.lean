import RunRights
open Patchelf Elf ClassView StoredNeeded I386Image
namespace Pointwise
def offsets (os : Moved.Occurrences) (rs : List Span) : List Nat :=
  (os.flatMap fun o => List.range' o.2.pos o.1.size).filter fun x=> !(blocked rs x)
def unitWord (x : Nat) : Span × ByteArray := (⟨x,1⟩,⟨#[88]⟩)
def words (os : Moved.Occurrences) (rs : List Span) : Words := (offsets os rs).map unitWord

private theorem unitCodes (xs : List Nat) (x : Nat) :
    assigned (xs.map unitWord) x= if x ∈ xs then some 88 else none := by
  induction xs with
  | nil => simp [assigned]
  | cons a xs ih =>
    simp only [List.map_cons,List.mem_cons]
    simp only [assigned,List.findSome?_cons,unitWord] at ⊢
    by_cases e : a=x
    · subst a; simp; rfl
    · have miss : (if a≤x then (ByteArray.mk #[88])[x-a]? else none)=none := by
        split
        · apply getElem?_neg; change ¬ x-a<1;omega
        · rfl
      rw [miss]
      simpa only [Ne.symm e,false_or,assigned] using ih

theorem codes (os : Moved.Occurrences) (rs : List Span) (x : Nat) :
    assigned (words os rs) x=if requested os rs x then some 88 else none := by
  rw [words,unitCodes]
  congr 1
  simp only [offsets,List.mem_filter,List.mem_flatMap,requested,Bool.and_eq_true,List.any_eq_true]
  apply propext
  constructor
  · rintro ⟨⟨o,m,h⟩,free⟩
    rcases List.mem_range'.mp h with ⟨i,lt,eq⟩
    refine ⟨⟨o,m,?_⟩,free⟩
    simp only [region,Bool.and_eq_true,decide_eq_true_eq]
    omega
  · rintro ⟨⟨o,m,h⟩,free⟩
    simp only [region,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨⟨o,m,List.mem_range'.mpr ⟨x-o.2.pos,by omega,by omega⟩⟩,free⟩
end Pointwise
