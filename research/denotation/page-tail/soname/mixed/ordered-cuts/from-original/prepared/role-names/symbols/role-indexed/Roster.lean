import SymbolIndices
open Patchelf Elf ClassView
namespace OrdinaryNames
def On (xs : List α) (P : Nat → α → Prop) := ∀ i x, xs[i]?=some x → P i x
theorem nilOn (P : Nat → α → Prop) : On [] P := by simp [On]
theorem snocOn {xs : List α} (h : On xs P) (last : P xs.length x) : On (xs++[x]) P := by
  intro i y hy
  by_cases a : i<xs.length
  · exact h i y (by simpa [List.getElem?_append_left a] using hy)
  · have b := (List.getElem?_eq_some_iff.mp hy).choose
    have : i=xs.length := by simp at b;omega
    subst i
    have : x=y := by simpa using hy
    rwa [←this]
theorem pushed {xs : Array α} (h : On xs.toList P) (last : P xs.size x) : On (xs.push x).toList P := by
  simpa only [Array.toList_push] using snocOn h (by simpa using last : P xs.toList.length x)
theorem mapEq {xs : List α} {ys : List β} (g : α → γ) (f : β → γ)
    (size : xs.length=ys.length) (h : On xs (fun i x => (ys[i]?).map f=some (g x))) :
    xs.map g=ys.map f := by
  apply List.ext_getElem (by simpa)
  intro i a b; simp only [List.getElem_map]
  have hi : i<xs.length := by simpa using a
  have hi' : i<ys.length := by simpa using b
  have ok := h i xs[i] (List.getElem?_eq_getElem hi)
  simpa [List.getElem?_eq_getElem hi'] using Option.some.inj (by simpa [List.getElem?_eq_getElem hi'] using ok : some (f ys[i])=some (g xs[i])).symm
end OrdinaryNames
