import Std
example {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {y : β}
    (h : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y :=
  LawfulMonadAttach.canReturn_bind_imp' (m := Except ε) (x := x) (f := f) h
