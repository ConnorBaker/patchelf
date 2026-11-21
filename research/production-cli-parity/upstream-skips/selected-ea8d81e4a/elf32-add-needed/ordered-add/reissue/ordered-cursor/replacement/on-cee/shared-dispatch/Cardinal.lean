import SwapRows
open Patchelf Elf CLI ClassView OrderedAdd StoredNeeded
namespace BalancedSource
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
theorem countBalance (e : DependencyEdit) (xs : List ByteArray) :
    (e.apply xs).length=xs.length ↔ e.added.length=xs.countP (fun a => ¬(e.change a).isSome) := by
  have counts := List.length_eq_countP_add_countP (fun a => (e.change a).isSome) (l := xs)
  simp only [DependencyEdit.apply,List.length_append,List.length_filterMap_eq_countP]
  omega
theorem oneOccurrence (n : ByteArray) (xs : List ByteArray)
    (h : (DependencyEdit.request [n] [n] []).apply xs=swap xs) : xs.count n=1 := by
  have len : (swap xs).length=xs.length := by cases xs with
    | nil => rfl
    | cons a rest => cases rest <;> rfl
  have q := (countBalance _ _).mp ((congrArg List.length h).trans len)
  have flag (a : ByteArray) : (decide (¬((DependencyEdit.request [n] [n] []).change a).isSome))=(a==n) := by
    by_cases eq : a=n <;> simp [DependencyEdit.request,eq,rename]
  simp only [flag] at q
  have single : (DependencyEdit.request [n] [n] []).added.length=1 := by
    simp [DependencyEdit.request,addedDynamicStrings,prependNeededStrings,nameSet]
    rfl
  simpa [List.count_eq_countP,single] using q.symm
end BalancedSource
