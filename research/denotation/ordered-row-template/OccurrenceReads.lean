import Mathlib.Data.List.Defs
import ElfTheory.Removal
open ElfTheory Editor.Header Editor.Dynamic
namespace OccurrenceReview
example (xs ys : List α) (mask : List Bool) : (xs.replaceIf mask ys).length = xs.length := by
  fun_induction List.replaceIf <;> simp_all

private def a : List WordRow := [(1,2),(14,7),(1,3),(30,2),(0,9)]
private def b : List WordRow := [(1,2),(1,3),(14,7),(30,2),(0,9)]

example (k : Nat) : NeededRead.values a k = NeededRead.values b k := by
  by_cases one : 1 = k
  · subst k; decide
  · by_cases tag : 14 = k
    · subst k; decide
    · simp [a,b,NeededRead.values,one,tag]

private def f : Format := ⟨false,false⟩
private def raw (rs : List WordRow) := DynamicRows.write f .empty rs
private def pool := ByteArray.mk #[0,0,97,98,0]
private def cut (rs : List WordRow) :=
  DynamicRows.select? f (raw rs) ((Removal.Filter.needed ["ab".toUTF8,"b".toUTF8]).vote [pool,pool,pool]) rs
example :
    (DynamicRows.scan f (raw a)).toOption = some a ∧ (DynamicRows.scan f (raw b)).toOption = some b ∧
    (cut a).map (·.after) = some [(14,7),(30,2),(0,3)] ∧
    (cut b).map (·.after) = some [(14,7),(30,2),(0,7)] := by decide +kernel
end OccurrenceReview
