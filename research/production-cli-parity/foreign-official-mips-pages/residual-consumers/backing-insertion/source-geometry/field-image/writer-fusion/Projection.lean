import RoomReplay
open Patchelf Elf ClassView
namespace Patchelf.Research.FieldFusion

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

theorem project_word (put : PutField α) (put' : PutField β) (π : α → β)
    (word : ∀ a s b k n, Projects (put a s b k n) (put' (π a) s b k n) π)
    (a : α) (s : Schema) (b : Nat) (k : Slot) (n cut : Nat) :
    Projects (if n ≥ cut then do let a ← put a s b k (n+advance); pure (.yield a)
      else pure (.yield a))
      (if n ≥ cut then do let a ← put' (π a) s b k (n+advance); pure (.yield a)
      else pure (.yield (π a))) (projectStep π) := by
  split
  · apply project_bind _ _ π _ _ (projectStep π) (word a s b k (n+advance))
    intro x z hz; cases hz; rfl
  · intro z hz; cases hz; rfl

theorem project_origins (v : View) (source : ByteArray) (cut advance : Nat)
    (put : PutField α) (put' : PutField β) (π : α → β)
    (word : ∀ a s b k n, Projects (put a s b k n) (put' (π a) s b k n) π)
    (a : α) : Projects (foldOrigins v source cut advance a put)
      (foldOrigins v source cut advance (π a) put') π := by
  unfold foldOrigins
  apply project_bind _ _ π _ _ π
  · apply project_list
    rintro ⟨k,n⟩ _ a
    exact project_word put put' π word a _ _ k n cut
  intro a
  apply project_bind _ _ π _ _ π
  · apply project_range
    intro i a
    exact project_word put put' π word a _ _ .offset _ cut
  intro a
  apply project_bind _ _ π _ _ π
  · apply project_range
    intro i a
    exact project_word put put' π word a _ _ .offset _ cut
  intro a z hz; cases hz; rfl

theorem project_same_bind (p : Except String α) (k : α → Except String β)
    (l : α → Except String γ) (π : β → γ) (h : ∀ x, Projects (k x) (l x) π) :
    Projects (p >>= k) (p >>= l) π :=
  project_bind p p id k l π (fun _ h => h) h

theorem project_room (v : View) (source : ByteArray) (area : Span) (page : Nat)
    (put : PutField α) (put' : PutField β) (π : α → β)
    (word : ∀ a s b k n, Projects (put a s b k n) (put' (π a) s b k n) π)
    (a : α) : Projects (roomFields v source a area page put)
      (roomFields v source (π a) area page put') (fun x => (x.1,π x.2)) := by
  unfold roomFields
  apply project_same_bind
  intro _
  apply project_same_bind
  intro _
  dsimp only
  split
  · intro z hz; cases hz; rfl
  · apply project_same_bind
    intro _
    apply project_same_bind
    intro alignment
    apply project_same_bind
    intro alignment
    apply project_same_bind
    intro _
    apply project_same_bind
    intro _
    apply project_bind _ _ π _ _ (fun x : Nat × α => (x.1,π x.2))
    · exact project_origins v source area.pos _ put put' π word a
    intro a z hz; cases hz; rfl

#print axioms project_room
end Patchelf.Research.FieldFusion
