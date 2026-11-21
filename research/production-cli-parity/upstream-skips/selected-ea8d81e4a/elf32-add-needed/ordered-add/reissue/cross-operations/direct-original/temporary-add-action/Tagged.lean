import Compose
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded OrderedAdd
namespace TemporaryDependency
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

def retag (old name : ByteArray) (r : Nat × ByteArray) :=
  if r.1 == 1 then (1,rename [(old,name)] r.2) else r

theorem tagged_replace (old name : ByteArray) (rs : List (Nat × ByteArray)) :
    ((DependencyEdit.request [] [] [(old,name)]).tagged rs.toArray).toList =
      rs.map (retag old name) := by
  simp [DependencyEdit.tagged,DependencyEdit.request,addedDynamicStrings,
    prependNeededStrings,nameSet]
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases r with | mk t n =>
      by_cases h : t = 1 <;> simp [retag,h,ih]

theorem tagged_remove_replace (old name : ByteArray) (rs : List (Nat × ByteArray)) :
    ((DependencyEdit.request [] [name] [(old,name)]).tagged
      ((1,name)::rs).toArray).toList =
      (rs.filter (fun r => !(r.1 == 1 && r.2 == name))).map (retag old name) := by
  simp [DependencyEdit.tagged,DependencyEdit.request,addedDynamicStrings,
    prependNeededStrings,nameSet]
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases r with | mk t n =>
      by_cases ht : t = 1 <;> by_cases hn : n = name <;> simp [retag,ht,hn,ih]

theorem tagged_exact_iff (old name : ByteArray) (rs : List (Nat × ByteArray)) :
    (DependencyEdit.request [] [name] [(old,name)]).tagged ((1,name)::rs).toArray =
      (DependencyEdit.request [] [] [(old,name)]).tagged rs.toArray ↔
        (1,name) ∉ rs := by
  rw [←Array.toList_inj,tagged_remove_replace,tagged_replace]
  constructor
  · intro h
    have lengths := congrArg List.length h
    simp only [List.length_map] at lengths
    have all := List.length_filter_eq_length_iff.mp lengths
    intro member
    have bad := all (1,name) member
    simp at bad
  · intro absent
    congr 1
    apply List.filter_eq_self.mpr
    intro r member
    cases r with | mk t n =>
      by_cases ht : t = 1 <;> by_cases hn : n = name <;> simp_all

theorem tagged_singleton_add (name : ByteArray) (rs : List (Nat × ByteArray)) :
    (DependencyEdit.request [name] [] []).tagged rs.toArray =
      ((1,(StringTable.findNullFrom name 0 0).getD name)::rs).toArray := by
  apply Array.toList_inj.mp
  simp [DependencyEdit.tagged,DependencyEdit.request,addedDynamicStrings,
    prependNeededStrings,nameSet,rename,List.eraseDups_cons]
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases r with | mk t n =>
      by_cases h : t = 1 <;> simp [h,ih]

theorem tagged_counted_iff (old name : ByteArray) (rs : List (Nat × ByteArray))
    (counted : (StringTable.findNullFrom name 0 0).getD name = name) :
    (DependencyEdit.request [] [name] [(old,name)]).tagged
      ((DependencyEdit.request [name] [] []).tagged rs.toArray) =
        (DependencyEdit.request [] [] [(old,name)]).tagged rs.toArray ↔
          (1,name) ∉ rs := by
  rw [tagged_singleton_add,counted,tagged_exact_iff]

/-- The alternative removes the source-certified prepended occurrence only. -/
theorem tagged_drop_head (old name : ByteArray) (rs : List (Nat × ByteArray)) :
    (DependencyEdit.request [] [] [(old,name)]).tagged
      (((1,name)::rs).drop 1).toArray =
      (DependencyEdit.request [] [] [(old,name)]).tagged rs.toArray := rfl
end TemporaryDependency
