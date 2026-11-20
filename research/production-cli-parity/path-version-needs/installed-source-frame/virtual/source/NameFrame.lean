import Patchelf.Elf.RuntimePathStop
open Patchelf.Elf Patchelf.Elf.ClassView

private theorem mapM_same {α β ε : Type} (xs : List α) (f g : α → Except ε β)
    (same : ∀ x ∈ xs, f x = g x) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.mapM_cons, same a (by simp), ih (fun x hx => same x (by simp [hx]))]

theorem names_frame (f : Format) (t₀ t₁ pool : ByteArray)
    (count : t₀.size / f.symbol.size = t₁.size / f.symbol.size)
    (same : ∀ i < t₁.size / f.symbol.size, f.field t₀ f.symbol (i*f.symbol.size) .name =
        f.field t₁ f.symbol (i*f.symbol.size) .name) :
    StoredRunpath.names f t₀ pool = StoredRunpath.names f t₁ pool := by
  unfold StoredRunpath.names
  rw [count]
  simp only [Array.mapM_eq_mapM_toList, Array.toList_range]
  congr 1
  apply mapM_same
  intro i hi
  rw [same i (List.mem_range.mp hi)]

#print axioms names_frame

def atName (pool : ByteArray) (i : Nat) : Except String (Option ByteArray) := do
  if i == 0 then return none
  let some s := (StringTable.mk pool).lookup i | throw "invalid dynamic symbol name"
  return some s

theorem names_values (f : Format) (a b p q : ByteArray)
    (count : a.size / f.symbol.size = b.size / f.symbol.size)
    (same : ∀ i < b.size / f.symbol.size,
      atName p (f.field a f.symbol (i*f.symbol.size) .name) =
      atName q (f.field b f.symbol (i*f.symbol.size) .name)) :
    StoredRunpath.names f a p = StoredRunpath.names f b q := by
  unfold StoredRunpath.names
  rw [count]
  simp only [Array.mapM_eq_mapM_toList, Array.toList_range]
  congr 1
  apply mapM_same
  intro i h
  exact same i (List.mem_range.mp h)

#print axioms names_values
