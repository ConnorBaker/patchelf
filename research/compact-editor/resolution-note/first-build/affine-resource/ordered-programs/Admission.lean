import End
import Prefix
open Editor Header Dynamic Affine
open private require from Editor.Dynamic
set_option linter.unusedSimpArgs false
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000
private theorem mapBind (x : Except ε α) (f : α → Except ε β) (g : β → γ) :
    (x >>= f).map g = x >>= fun a => (f a).map g := by cases x <;> rfl
private theorem mapIte (p : Prop) [Decidable p] (x y : Except ε α) (f : α → β) :
    (if p then x else y).map f = (if p then x.map f else y.map f) := by split <;> rfl
private theorem mapOk (x : α) (f : α → β) : (pure x : Except ε α).map f = pure (f x) := rfl
private theorem mapFail (e : ε) (f : α → β) : (throw e : Except ε α).map f = throw e := rfl
private theorem bindSame {a : Except ε α} {f g : α → Except ε β} (h : ∀ x, f x = g x) :
    (a >>= f) = (a >>= g) := by rw [funext h]
theorem defaultAppends (src : ByteArray) (length : Nat) (ps ss : Array Entry) (md : List Area) (s : MemorySupport) (rs : List Area) (align : Nat) (extra : Option Nat) :
    let chosen := gather src length ps ss md s rs align none extra
    chosen.map Layout.cut = chosen.map (fun _ => none) := by
  dsimp only
  cases h₁ : (ps.toList.filter (·.kind == 1)).head? <;> cases h₂ : ps[0]? <;>
    cases hp : pageSizes.reverse.find? (compatible ps) <;>
    simp only [gather,h₁,h₂,hp,Option.isNone_none,Option.getD_none,Option.isSome_none,Bool.false_and,
      Bool.false_eq_true,↓reduceIte,mapBind,defaultCut,Option.map_none] <;> try rfl
  iterate 10 (apply bindSame; intro _)
  cases hx : ps.toList.filter (·.kind == 6) with
  | nil => simp only [hx,mapIte,mapBind,mapOk,mapFail]
  | cons a rest =>
    cases rest <;> simp only [hx,mapIte,mapBind,mapOk,mapFail]
