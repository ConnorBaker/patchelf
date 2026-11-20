import Patchelf.Elf.ClassCacheNotes
open Patchelf.Elf.ClassView

namespace PageOriginReview
abbrev Inside (s : Span) (x : Nat) := s.pos ≤ x ∧ x < s.pos+s.len

theorem intersects (a : Inside s x) (b : Inside t x) : s.overlaps t = true := by
  simp [Inside] at a b
  simp [Span.overlaps]
  omega

/-- A concrete reader can choose any result in the conservatively zeroed tail
    or an unreadable page. A zero-filesz partial page can either be mapped or
    leave the prior byte in place. Other mapped bytes have a literal file origin. -/
def Step (l : LoadPages) (x : Nat) (old new : Option Nat) : Prop :=
  if Inside l.zeroVA x then True
  else if Inside l.fileVA x then l.readable = true →
    new = some (l.fileBase+x-l.fileVA.pos) ∨ (l.hasFile = false ∧ new = old)
  else new = old

def Frame (w : Span) (origin : Option Nat) (image : Nat → Option Nat) : Prop :=
  ∀ file, origin = some file → ∀ x, Inside w x → image x = some (file+x-w.pos)

theorem step_frame (prev : Frame w (pageOrigin ls w) old)
    (acts : ∀ x, Step l x (old x) (new x)) :
    Frame w (pageOrigin (ls ++ [l]) w) new := by
  intro file result x bound
  simp only [pageOrigin,List.foldl_append,List.foldl_cons,List.foldl_nil] at result
  change (if l.zeroVA.overlaps w then none else
    if !l.fileVA.overlaps w then pageOrigin ls w else
    if !l.readable then none else
    if l.hasFile && decide (l.fileVA.pos ≤ w.pos) && decide (w.pos+w.len ≤ l.fileVA.pos+l.fileVA.len) then
      some (l.fileBase + w.pos - l.fileVA.pos)
    else (pageOrigin ls w).filter (fun o => o+l.fileVA.pos == l.fileBase+w.pos)) = some file at result

  have trans := acts x
  by_cases z : l.zeroVA.overlaps w = true
  · simp [z] at result
  have nz : ¬Inside l.zeroVA x := fun atX => z (intersects atX bound)
  simp [Step,nz] at trans
  by_cases touch : l.fileVA.overlaps w = true
  · simp [z,touch] at result
    by_cases readable : l.readable = true
    · simp [readable] at result
      by_cases cover : l.hasFile = true ∧ l.fileVA.pos ≤ w.pos ∧ w.pos+w.len ≤ l.fileVA.pos+l.fileVA.len
      · rcases cover with ⟨mapped,lo,hi⟩
        simp [mapped,lo,hi] at result
        have atX : Inside l.fileVA x := by unfold Inside at *; omega
        have byte := (if_pos atX ▸ trans) readable
        rcases byte with byte | ⟨impossible,_⟩
        · rw [byte]; congr 1; unfold Inside at *; omega
        · simp [mapped] at impossible
      · have notCover : ¬((l.hasFile = true ∧ l.fileVA.pos ≤ w.pos) ∧ w.pos+w.len ≤ l.fileVA.pos+l.fileVA.len) := fun h => cover ⟨h.1.1,h.1.2,h.2⟩
        simp [notCover] at result
        cases oldEq : pageOrigin ls w with
        | none => simp [oldEq] at result
        | some orig =>
          simp [oldEq] at result
          obtain ⟨rfl,coord⟩ := result
          by_cases atX : Inside l.fileVA x
          · have disj := (if_pos atX ▸ trans) readable
            rcases disj with byte | ⟨_,retained⟩
            · rw [byte]; congr 1; unfold Inside at *; omega
            · rw [retained]; exact prev _ oldEq _ bound
          · simp [atX] at trans
            rw [trans]; exact prev _ oldEq _ bound
    · simp [readable] at result
  · have off : ¬Inside l.fileVA x := fun atX => touch (intersects atX bound)
    simp [z,touch] at result
    simp [off] at trans
    rw [trans]; exact prev _ result _ bound

/-- A loading world starts from any previous image and applies every
    PT_LOAD's page action in the file's order. -/
inductive Image : List LoadPages → (Nat → Option Nat) → Prop
  | initial (old : Nat → Option Nat) : Image [] old
  | apply (previous : Image layers old) (change : ∀ x, Step l x (old x) (new x)) :
      Image (layers ++ [l]) new

theorem pageOrigin_sound (world : Image layers image) : Frame w (pageOrigin layers w) image := by
  induction world with
  | initial => intro file h; cases h
  | apply _ change ih => exact step_frame ih change

#print axioms pageOrigin_sound
end PageOriginReview
