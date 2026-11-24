import Admission
namespace Editor.Dynamic
open Header (Area Entry Writes emit)
open private E Image Image.pool Image.load Image.ps Image.ss Image.strtab Image.metadata Image.placementReads tailPool? poolFields require place from Editor.Dynamic
set_option maxHeartbeats 3000000
{{plan}}
abbrev alloc (v : Image) (src pool : ByteArray) page (m : MemorySupport) (s : List Area) r :=
  freshPlace src pool (Image.ps v) (Image.ss v) (Image.metadata v) m s (Image.strtab v).alignment page (keepSectionResidue := r)
abbrev oldAlloc (v : Image) (src pool : ByteArray) page (m : MemorySupport) (s : List Area) r :=
  former src pool (Image.ps v) (Image.ss v) (Image.metadata v) m s (Image.strtab v).alignment page (keepSectionResidue := r)
example : place v src pool page reads move = plan (alloc v src pool page) v src pool reads move := rfl

{{formerPlace}}
example : formerPlace v src pool page reads move = plan (oldAlloc v src pool page) v src pool reads move := rfl

private theorem retry {a b : Bool → E α} {finish : α → E β} {out}
    (agree : ∀ r x, a r = .ok x → ∀ k, b k = a k) :
    ((a true >>= finish) <|> (a false >>= finish)) = .ok out →
    ((b true >>= finish) <|> (b false >>= finish)) = .ok out := by
  cases ht : a true with
  | ok x => rw [agree true x ht true,agree true x ht false,ht]; exact id
  | error t =>
    cases hf : a false with
    | ok x => rw [agree false x hf true,agree false x hf false,ht,hf]; exact id
    | error e => intro h; contradiction

private theorem bindKept {x : E α} {f g : α → E β} {out}
    (same : ∀ y, f y = .ok out → g y = .ok out) :
    (x >>= f) = .ok out → (x >>= g) = .ok out := by
  cases x with | error => exact id | ok y => exact same y

private theorem ifKept {p : Prop} [Decidable p] {a b c d : E α} {x}
    (t : a = .ok x → b = .ok x) (e : c = .ok x → d = .ok x) :
    (if p then a else c) = .ok x → (if p then b else d) = .ok x := by split <;> assumption
theorem winner {v : Image} {src pool page reads move ws}
    (prev : formerPlace v src pool page reads move = .ok ws) :
    place v src pool page reads move = .ok ws := by
  change plan (alloc v src pool page) v src pool reads move = _
  change plan (oldAlloc v src pool page) v src pool reads move = .ok ws at prev
  revert prev
  have agree (m s r x) (h : oldAlloc v src pool page m s r = .ok x) (k) :
      alloc v src pool page m s k = oldAlloc v src pool page m s k :=
    sameAfterSuccess h _ _ _ _ _ _ _ _ _ _ _
  cases reads <;> unfold plan <;> apply ifKept <;> try exact id
  all_goals
    apply bindKept
    rintro ⟨m,s⟩
    let tail := fun (l : Entry) (stay : Bool) => do
      let ws ← tailPool? v src pool m.ranges s l stay
      guard (Header.preserves src s ws)
      return ws
    let other := (Image.ps v).findSome? (fun l => if l.base == (Image.load v).base then none else tail l false)
    dsimp only
    cases h₁ : tail (Image.load v) true <;> cases h₂ : tail (Image.load v) false <;> cases h₃ : other <;>
      cases move <;> dsimp only [tail,other] at h₁ h₂ h₃ <;> simp only [h₁,h₂,h₃,Bool.not_true,Bool.not_false,
        ite_true,ite_false,reduceCtorEq] <;> first | exact id | (apply retry; exact agree m s)
#print axioms winner
end Editor.Dynamic
