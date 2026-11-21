import RoomWords
open Patchelf Elf ClassView StoredNeeded
open Patchelf.Research Growth ClassWrites ProductionInsertion
namespace PoolAppend.SymbolOwners
def Projects (p : Except String α) (q : Except String β) (π : α → β) : Prop :=
  ∀ x, p = .ok x → q = .ok (π x)

theorem project_bind (p : Except String α) (q : Except String β) (π : α → β)
    (k : α → Except String γ) (l : β → Except String δ) (ρ : γ → δ)
    (first : Projects p q π) (next : ∀ x, Projects (k x) (l (π x)) ρ) :
    Projects (p >>= k) (q >>= l) ρ := by
  intro z hz
  cases hp : p with
  | error e => rw [hp] at hz; contradiction
  | ok x =>
    have hq := first x hp
    rw [hq]
    exact next x z (by simpa [hp] using hz)

def projectStep (π : α → β) : ForInStep α → ForInStep β
  | .done a => .done (π a)
  | .yield a => .yield (π a)

theorem project_list (xs : List ι) (f : ι → α → Except String (ForInStep α))
    (g : ι → β → Except String (ForInStep β)) (π : α → β)
    (each : ∀ i ∈ xs, ∀ a, Projects (f i a) (g i (π a)) (projectStep π))
    (a : α) : Projects (forIn xs a f) (forIn xs (π a) g) π := by
  induction xs generalizing a with
  | nil => intro z hz; cases hz; rfl
  | cons i is ih =>
    intro z hz
    simp only [List.forIn_cons] at hz ⊢
    cases hi : f i a with
    | error e => rw [hi] at hz; contradiction
    | ok step =>
      have h := each i (by simp) a step hi
      rw [h]
      cases step with
      | done b =>
        rw [hi] at hz
        have bz : b = z := Except.ok.inj hz
        subst z
        rfl
      | yield b =>
        exact ih (fun j hj => each j (by simp [hj])) b z (by rw [hi] at hz; exact hz)

theorem project_range (n : Nat) (f : Nat → α → Except String (ForInStep α))
    (g : Nat → β → Except String (ForInStep β)) (π : α → β)
    (each : ∀ i : Fin n, ∀ a, Projects (f i a) (g i (π a)) (projectStep π))
    (a : α) : Projects (forIn [:n] a f) (forIn [:n] (π a) g) π := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.forIn_eq_forIn_range']
  exact project_list _ f g π (fun i h => each ⟨i,by simpa [Std.Legacy.Range.size] using h⟩) a


theorem project_same_bind (p : Except String α) (k : α → Except String β)
    (l : α → Except String γ) (π : β → γ) (h : ∀ x, Projects (k x) (l x) π) :
    Projects (p >>= k) (p >>= l) π :=
  project_bind p p id k l π (fun _ h => h) h

abbrev PutField (α : Type) := α → Schema → Nat → Slot → Nat → Except String α
def foldOwners (v : View) (source : ByteArray) (out : α) (moves : Array Move) (put : PutField α) :
    Except String α := do
  let mut target := out
  let f := v.format
  for s in v.sections do
    if s.kind == 2 || s.kind == 11 then
      let schema := f.symbol
      need (s.file.len % schema.size == 0) "partial symbol table"
      for i in [:s.file.len/schema.size] do
        let base := s.file.pos+i*schema.size
        let sym := f.field source schema base
        if let some m := moves.find? (fun m => m.index == sym .link) then
          need (sym .value == m.old.addr && sym .fileSize == 0 &&
            sym .info % 16 == 3) "unhandled symbolic reference to moved storage"
          target ← put target schema base .value m.addr
  return target

theorem project_owners (v : View) (source : ByteArray) (moves : Array Move)
    (put : PutField α) (put' : PutField β) (π : α → β)
    (word : ∀ a s b k n, Projects (put a s b k n) (put' (π a) s b k n) π)
    (a : α) : Projects (foldOwners v source a moves put)
      (foldOwners v source (π a) moves put') π := by
  unfold foldOwners
  apply project_bind _ _ π _ _ π
  · rw [←Array.forIn_toList,←Array.forIn_toList]
    apply project_list
    intro s _ a
    dsimp only
    split
    · apply project_same_bind
      intro _
      apply project_bind _ _ π _ _ (projectStep π)
      · apply project_range
        intro i a
        dsimp only
        split
        · apply project_same_bind
          intro _
          apply project_bind _ _ π _ _ (projectStep π) (word a _ _ _ _)
          intro a z hz; cases hz; rfl
        · intro z hz; cases hz; rfl
      intro a z hz; cases hz; rfl
    · intro z hz; cases hz; rfl
  intro a z hz; cases hz; rfl

private instance (s : Schema) (b size : Nat) (k : Slot) (n : Nat) : Decidable (Fits s b size k n) := by
  unfold Fits; infer_instance

def elect (f : Format) (size : Nat) (ws : Words) (s : Schema) (b : Nat) (k : Slot) (n : Nat) : Except String Words :=
  if Fits s b size k n then .ok (assignment f ⟨s,b,k,n⟩ 0 :: ws)
  else .error s!"value or location out of range for {repr k}"

def selections (v : View) (src : ByteArray) (moves : Array Move) : Except String Words :=
  foldOwners v src [] moves (elect v.format src.size)

theorem owner_written (v : View) (src prior : ByteArray) (moves : Array Move)
    (size : prior.size=src.size) (found : selections v src moves=.ok ws) :
    transportOwners v src prior moves=.ok (emit prior ws) := by
  have word : ∀ acc s b k n, Projects (elect v.format src.size acc s b k n)
      (v.format.put (emit prior acc) s b k n) (emit prior) := by
    intro acc s b k n z hz
    unfold elect at hz
    split at hz
    · rename_i fits
      cases hz
      have h := field_assignment v.format (emit prior acc) s b k n (by simpa [size] using fits)
      simpa [assignment,emit,oneCopy] using h
    · contradiction
  exact project_owners v src moves (elect v.format src.size) v.format.put (emit prior) word [] ws found

def admit (v : View) (src : ByteArray) (moves : Array Move) :
    Except String {ws : Words // ∀ b : ByteArray, b.size=src.size →
      transportOwners v src b moves=.ok (emit b ws)} :=
  match h : selections v src moves with
  | .error e => .error e
  | .ok ws => .ok ⟨ws,fun b size => owner_written v src b moves size h⟩
end PoolAppend.SymbolOwners
