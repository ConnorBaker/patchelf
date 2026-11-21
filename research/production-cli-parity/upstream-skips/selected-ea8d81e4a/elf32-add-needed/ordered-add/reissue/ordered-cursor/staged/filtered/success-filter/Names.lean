import Patchelf.Elf.ClassNeeded
open Patchelf Elf ClassView
namespace CacheRemoval
abbrev Key := Nat × Nat
abbrev Name := Nat × ByteArray
def enrolled (rs : Array Key) (tags : Nat → Bool := stringRefTag) := rs.toList.filter (tags ·.1)
def keepName (names : List ByteArray) (x : Name) := !(x.1 == 1 && names.contains x.2)
def keepKey (pool : ByteArray) (names : List ByteArray) (x : Key) :=
  !(x.1 == 1 && ((StringTable.mk pool).lookup x.2).any names.contains)

private theorem strings_rows (pool : ByteArray) (rs : Array Key) (tags : Nat → Bool) :
    refStrings pool rs tags = List.toArray <$> (enrolled rs tags).mapM (readRef pool) := by
  rcases rs with ⟨xs⟩
  unfold refStrings readRefs enrolled
  rw [List.filterMapM_toArray]
  dsimp only
  congr 1
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hx : tags x.1 <;> simp [hx,ih]

theorem selectOk (f : α → Except ε β) (p : α → Bool) (q : β → Bool)
    {xs : List α} {ys : List β} (seen : xs.mapM f = .ok ys)
    (per : ∀ x y, y ∈ ys → f x = .ok y → p x = q y) :
    (xs.filter p).mapM f = .ok (ys.filter q) := by
  induction xs generalizing ys with
  | nil => cases seen; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at seen
    cases hx : f x <;> cases hs : xs.mapM f <;> simp [hx,hs,bind,Except.bind,pure,Except.pure] at seen
    subst ys
    have eq := per _ _ (List.mem_cons_self ..) hx
    have tail := ih hs (fun _ _ m => per _ _ (List.mem_cons_of_mem _ m))
    cases b : p x <;> simp [b,←eq,hx,tail,bind,Except.bind,pure,Except.pure]

theorem refs_removed (pool : ByteArray) (names : List ByteArray) (old fresh : Array Key) (original : Array Name)
    {tags : Nat → Bool} (source : refStrings pool old tags=Except.ok original)
    (keys : enrolled fresh tags = (enrolled old tags).filter (keepKey pool names)) :
    refStrings pool fresh tags=Except.ok (keptDynamicStrings names false original) := by
  rw [strings_rows] at source ⊢
  cases read : (enrolled old tags).mapM (readRef pool) with
  | error e => rw [read] at source; contradiction
  | ok xs =>
    rw [read] at source; cases source
    have selected := selectOk (readRef pool) (keepKey pool names) (keepName names) read (by
      intro x y _ hx
      unfold readRef at hx
      cases h : (StringTable.mk pool).lookup x.2 <;> simp [h] at hx
      cases hx; simp [keepKey,keepName,h])
    rw [keys,selected]
    change Except.ok (xs.filter (keepName names)).toArray = _
    simp [keptDynamicStrings]
    exact List.filter_congr fun x _ => by simp [keepName]
end CacheRemoval
