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

private theorem select (pool : ByteArray) (names : List ByteArray) (xs : List Key) (ys : List Name)
    (h : xs.mapM (readRef pool)=Except.ok ys) :
    (xs.filter (keepKey pool names)).mapM (readRef pool) = Except.ok (ys.filter (keepName names)) := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    cases rx : readRef pool x with
    | error e => rw [rx] at h; contradiction
    | ok y =>
      cases rr : xs.mapM (readRef pool) with
      | error e => rw [rx,rr] at h; contradiction
      | ok tail =>
        rw [rx,rr] at h
        cases h
        have eq : keepKey pool names x=keepName names y := by
          unfold readRef at rx
          cases s : (StringTable.mk pool).lookup x.2 with
          | none => simp [s] at rx
          | some b => simp [s] at rx; cases rx; simp [keepKey,keepName,s]
        have rest := ih _ rr
        cases k : keepKey pool names x <;>
          simp [k,←eq,rest,rx] <;> rfl

theorem refs_removed (pool : ByteArray) (names : List ByteArray) (old fresh : Array Key) (original : Array Name)
    {tags : Nat → Bool} (source : refStrings pool old tags=Except.ok original)
    (keys : enrolled fresh tags = (enrolled old tags).filter (keepKey pool names)) :
    refStrings pool fresh tags=Except.ok (keptDynamicStrings names false original) := by
  rw [strings_rows] at source ⊢
  cases read : (enrolled old tags).mapM (readRef pool) with
  | error e => rw [read] at source; contradiction
  | ok xs =>
    rw [read] at source; cases source
    rw [keys,select _ _ _ _ read]
    change Except.ok (xs.filter (keepName names)).toArray = _
    unfold keptDynamicStrings
    rw [List.filter_toArray]
    simp
    apply List.filter_congr
    intro x _
    simp [keepName]
end CacheRemoval
