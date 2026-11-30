import Local

/-! Interpret a fallible ELF reading against a file and retain evidence of source selection. -/

open Editor Header Acquisition

namespace FileReading

abbrev eval (b : ByteArray) (x : Reading α) := x.run.run b

@[simp] theorem evalBind (x : Reading α) (k : α → Reading β) (b : ByteArray) :
    eval b (x >>= k) = eval b x >>= fun a => eval b (k a) := reading_bind (View.source b) x k
@[simp] theorem evalPure (v : α) : eval b (pure v) = .ok v := rfl

@[simp] theorem okBind (v : α) (k : α → Except String β) : (Except.ok v >>= k) = k v := rfl

def verified (p : Prop) [Decidable p] := if h : p then some (PLift.up h) else none

theorem okOfSome {a : Except String α} (h : a.toOption = some v) : a = .ok v := by
  cases a <;> simp_all [Except.toOption]

end FileReading
