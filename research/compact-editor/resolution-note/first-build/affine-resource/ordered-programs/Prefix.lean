import Tail
open Editor Editor.Header Editor.Dynamic Affine
set_option linter.unusedSimpArgs false
set_option maxRecDepth 9000
set_option maxHeartbeats 3000000
private theorem mapBind (x : Except ε α) (f : α → Except ε β) (g : β → γ) :
    (x >>= f).map g = x >>= fun a => (f a).map g := by cases x <;> rfl
private theorem mapOk (x : α) (f : α → β) : (pure x : Except ε α).map f = pure (f x) := rfl
private theorem mapFail (e : ε) (f : α → β) : (throw e : Except ε α).map f = throw e := rfl
private theorem mapIte (p : Prop) [Decidable p] (x y : Except ε α) (f : α → β) :
    (if p then x else y).map f = (if p then x.map f else y.map f) := by split <;> rfl
private theorem bindSame {a : Except ε α} {f g : α → Except ε β} (h : ∀ x, f x = g x) :
    (a >>= f) = (a >>= g) := by rw [funext h]
theorem agrees (src payload : ByteArray) (ps ss : Array Entry) (md : List Area) (s : MemorySupport) (spans : List Area)
    (alignment : Nat) (page extra : Option Nat) :
    placed src payload ps ss md s spans alignment page extra = freshPlace src payload ps ss md s spans alignment page extra := by
  cases h₁ : (ps.toList.filter (·.kind == 1)).head? <;> cases h₂ : ps[0]? <;>
    simp only [placed,gather,freshPlace,h₁,h₂,mapBind,mapOk,mapFail,mapIte] <;> try rfl
  rename_i first row
  apply bindSame
  intro _
  cases hp : pageSizes.reverse.find? (compatible ps) <;> simp only [hp,mapBind,mapOk,mapFail,mapIte] <;> try rfl
  rename_i usable
  repeat' (apply bindSame; intro _)
  have t (off va segOff segVa delta pad loadAlign : Nat) (joint : Prop) [Decidable joint] :=
    Simulation.tail src payload ps ss md s ⟨row.base,ps.size*(format src).stride true⟩ first first.va usable
      off va segOff segVa delta pad loadAlign (decide joint) extra
  simp only [Simulation.new,Simulation.old,mapBind,mapOk,mapFail,mapIte,decide_eq_true_eq] at t
  apply t
#print axioms agrees
