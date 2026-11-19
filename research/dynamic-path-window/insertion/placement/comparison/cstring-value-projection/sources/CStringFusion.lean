import GrowthCString
import Std.Data.Iterators.Lemmas.Combinators.TakeWhile
import Init.Data.Iterators.Lemmas.Combinators.FilterMap
import Std.Data.Iterators.Lemmas.Producers.Range
import Init.Data.Range.Polymorphic.NatLemmas
open Std Std.Iterators
namespace ElfDenotation.Growth.CStringFusion

def original (n : Nat) (bytes : Fin n → UInt8) : List UInt8 :=
  ((List.finRange n).map bytes).takeWhile (· != 0)
def fused (n : Nat) (bytes : Fin n → UInt8) : List UInt8 :=
  ((0...n).iter.map (fun i => if h : i < n then bytes ⟨i,h⟩ else 0)).takeWhile (· != 0) |>.toList

theorem fused_eq (n : Nat) (bytes : Fin n → UInt8) : fused n bytes = original n bytes := by
  unfold fused original
  rw [Iter.toList_takeWhile_of_finite, Iter.toList_map]
  simp only [Std.Rco.toList_iter, ← List.range_eq_toList_rco]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map, List.getElem_range, List.getElem_finRange]
    split
    · rfl
    · simp_all
end ElfDenotation.Growth.CStringFusion
