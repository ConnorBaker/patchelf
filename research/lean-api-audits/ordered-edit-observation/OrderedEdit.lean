import Patchelf.Elf.OrderedAdd

namespace OrderedEdit
open Patchelf.Elf ClassView OrderedAdd

/-- Select decoded rows, retaining the order and multiplicity observed by this reader. -/
def select (accept : Nat → Bool) (rows : StringRefs) : StringRefs :=
  rows.filter fun r => accept r.1

private theorem select_tail (e : DependencyEdit) (p : Nat → Bool) (xs : List (Nat × ByteArray)) :
    let act := fun (r : Nat × ByteArray) =>
      if r.1 == 1 then (e.change r.2).map (1,·) else some r
    (xs.filterMap act).filter (fun r => p r.1) =
      if p 1 then (xs.filter fun r => p r.1).filterMap act else xs.filter fun r => p r.1 := by
  dsimp only
  induction xs with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨k,n⟩ := r
    by_cases h : k = 1
    · subst k
      cases hn : e.change n <;> cases hp : p 1 <;> simp_all
    · cases hk : p k <;> cases hp : p 1 <;> simp_all

/-- Any tag-based reader which sees NEEDED sees exactly the edit. All other tag readers are stable. -/
theorem select_edit (e : DependencyEdit) (p : Nat → Bool) (rs : StringRefs) :
    select p (e.tagged rs) = if p 1 then e.tagged (select p rs) else select p rs := by
  apply Array.toList_inj.mp
  have pre (ns : List ByteArray) :
      (ns.map fun n => (1,n)).filter (fun r => p r.1) =
      (if p 1 then ns.map fun n => (1,n) else []) := by
    induction ns with
    | nil => simp
    | cons a xs ih => cases hp : p 1 <;> simp_all
  have tail := select_tail e p rs.toList
  have head := pre e.added
  cases hp : p 1 <;> simp [hp] at head tail <;>
    simp only [select,DependencyEdit.tagged,Array.toList_filter,Array.toList_append,Array.toList_map,
      Array.toList_filterMap,List.filter_append] <;>
    simp_all

/-- Existing path occurrences can be changed in place at a non-NEEDED tag, in either order. -/
theorem set_existing (e : DependencyEdit) (tag : Nat) (notNeeded : tag ≠ 1)
    (name : Option ByteArray) (rs : StringRefs) :
    setPathRefs tag name (e.tagged rs) = e.tagged (setPathRefs tag name rs) := by
  apply Array.toList_inj.mp
  simp only [setPathRefs,DependencyEdit.tagged,Array.toList_map,Array.toList_append,
    Array.toList_filterMap,List.map_append,List.map_map,List.map_filterMap,
    List.filterMap_map]
  congr 1
  congr 1
  funext ⟨k,n⟩
  by_cases h : k = 1
  · subst k
    cases hn : e.change n <;> simp [hn,pathTag]
  · cases hp : pathTag k <;> simp [h,hp,notNeeded]

end OrderedEdit
