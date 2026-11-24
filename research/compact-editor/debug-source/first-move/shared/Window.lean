import Batteries.Tactic.OpenPrivate
import Editor.Header
import Init.Data.Array.Find
open Editor.Header
open private pageOwner fileOrigin from Editor.Header
namespace LoadWindow

def extended (p : Entry) (n : Nat) : Entry :=
  {p with va := p.va-n, file := ⟨p.file.pos-n,p.file.len+n⟩, extent := p.extent+n}

private theorem origin (p : Entry) (n q lo hi : Nat)
    (fit : n ≤ p.va) (alive : 0 < p.file.len) (shape : p.file.len ≤ p.extent)
    (sameVA : (p.va-n)/q = p.va/q) (sameFile : (p.file.pos-n)/q = p.file.pos/q) :
    fileOrigin (extended p n) q lo hi = fileOrigin p q lo hi := by
  have bound : p.va-n+(p.file.len+n) = p.va+p.file.len := by omega
  simp [fileOrigin,extended,alive,shape,sameVA,sameFile,bound,
    show 0 < p.file.len+n by omega]

private theorem selected {α β} (a b : Array α) (x y : α) (p : α → Bool) (f : α → β)
    (predicate : p x = p y) (value : p x = true → f x = f y) :
    ((a.push x ++ b).findRev? p).map f = ((a.push y ++ b).findRev? p).map f := by
  simp only [Array.findRev?_eq_find?_reverse,Array.reverse_append,Array.reverse_push,
    Array.find?_append,Array.find?_singleton]
  cases h : b.reverse.find? p with
  | some hit => simp
  | none =>
    simp [predicate]
    split <;> simp_all

/-- A LOAD extended backwards inside its original first page has the same
    effective elected flags and file origins, including all last-page BSS reads. -/
theorem page (before after : Array Entry) (p : Entry) (n q lo hi : Nat)
    (fit : n ≤ p.va) (alive : 0 < p.file.len) (shape : p.file.len ≤ p.extent)
    (sameVA : (p.va-n)/q = p.va/q) (sameFile : (p.file.pos-n)/q = p.file.pos/q) :
    let read := fun ps => (pageOwner ps q lo).map (fun s => (s.info,fileOrigin s q lo hi))
    read (before.push (extended p n) ++ after) = read (before.push p ++ after) := by
  apply selected
  · have endPos : p.va-n+(p.extent+n) = p.va+p.extent := by omega
    simp [extended,sameVA,endPos,show 0 < p.extent+n by omega, show 0 < p.extent by omega]
  · intro _; exact congrArg (Prod.mk p.info) (origin p n q lo hi fit alive shape sameVA sameFile)
end LoadWindow
namespace LoadWindow
private theorem reading (old new : Array Entry) (q : Nat)
    (same : ∀ lo hi, (pageOwner new q lo).map (fun p => (p.info,fileOrigin p q lo hi)) =
      (pageOwner old q lo).map (fun p => (p.info,fileOrigin p q lo hi)))
    (accept : Nat → Bool) (pos va len : Nat) :
    filePagesWith new q accept pos va len = filePagesWith old q accept pos va len := by
  unfold filePagesWith
  congr 3
  funext i _
  cases Std.Rco.HasRcoIntersection.intersection (va...(va+len)) (i*q...((i+1)*q)) with
  | mk lo hi =>
    have consistent := same lo hi
    cases h : pageOwner new q lo <;>
      cases k : pageOwner old q lo <;>
        simp [h,k] at consistent ⊢
    simp [consistent]

theorem allReads (before after : Array Entry) (p : Entry) (n q : Nat)
    (fit : n ≤ p.va) (alive : 0 < p.file.len) (shape : p.file.len ≤ p.extent)
    (sameVA : (p.va-n)/q = p.va/q) (sameFile : (p.file.pos-n)/q = p.file.pos/q)
    (accept : Nat → Bool) (pos va len : Nat) :
    filePagesWith (before.push (extended p n) ++ after) q accept pos va len =
    filePagesWith (before.push p ++ after) q accept pos va len := by
  apply reading
  exact fun lo hi => page before after p n q lo hi fit alive shape sameVA sameFile

private theorem changeOther (a b : Array Entry) (x y : Entry) (hx : x.kind ≠ 1) (hy : y.kind ≠ 1)
    (q : Nat) (accept : Nat → Bool) (pos va len : Nat) :
    filePagesWith (a.push x ++ b) q accept pos va len =
    filePagesWith (a.push y ++ b) q accept pos va len := by
  apply reading
  intro lo hi
  apply selected
  · simp [beq_eq_false_iff_ne.mpr hx,beq_eq_false_iff_ne.mpr hy]
  · simp [hx]

/-- Also change the selected later PT_DYNAMIC owner. Its fields are irrelevant to LOAD election. -/
theorem directory (a b c : Array Entry) (l old new : Entry) (n q : Nat)
    (oldKind : old.kind ≠ 1) (newKind : new.kind ≠ 1)
    (fit : n ≤ l.va) (alive : 0 < l.file.len) (shape : l.file.len ≤ l.extent)
    (sameVA : (l.va-n)/q = l.va/q) (sameFile : (l.file.pos-n)/q = l.file.pos/q)
    (accept : Nat → Bool) (pos va len : Nat) :
    filePagesWith ((a.push (extended l n) ++ b).push new ++ c) q accept pos va len =
    filePagesWith ((a.push l ++ b).push old ++ c) q accept pos va len := by
  apply Eq.trans (changeOther _ _ new old newKind oldKind ..)
  simpa only [Array.push_eq_append, Array.append_assoc] using
    (allReads a (b.push old ++ c) l n q fit alive shape sameVA sameFile accept pos va len)
end LoadWindow
