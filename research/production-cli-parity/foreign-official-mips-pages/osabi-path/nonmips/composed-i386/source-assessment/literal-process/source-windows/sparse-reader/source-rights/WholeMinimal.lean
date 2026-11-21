import Patchelf.Elf.ClassCacheNotes
open Patchelf Elf ClassView
namespace CacheRights
private theorem nilWalk (f : Format) (bs : ByteArray) (align : Nat → Nat)
    (l r : Nat → Span → Span → Span → Option RuntimeCacheNote)
    (same : ∀ k v n d, (l k v n d).isNone=(r k v n d).isNone) (fuel p : Nat)
    (a b : List RuntimeCacheNote) (acc : a.isEmpty=b.isEmpty) :
    (recordsIn.walk f bs l align p a fuel).map List.isEmpty =
    (recordsIn.walk f bs r align p b fuel).map List.isEmpty := by
  induction fuel generalizing p a b with
  | zero => simpa [recordsIn.walk,Except.map,Pure.pure,Except.pure] using acc
  | succ fuel ih =>
    simp only [recordsIn.walk.eq_2,Bind.bind,Except.bind,Pure.pure,Except.pure]
    split
    · simpa [Except.map] using acc
    · split
      · simpa [Except.map] using acc
      · apply ih
        generalize hx : l _ _ _ _ = x
        generalize hy : r _ _ _ _ = y
        have : x.isNone=y.isNone := by rw [←hx,←hy]; apply same
        cases x <;> cases y <;> simp_all
theorem bytesOnly (f : Format) (a b : RuntimeNoteArea) (bs : ByteArray)
    (len : a.area.len=b.area.len) (align : a.alignment=b.alignment)
    (old : cacheNotesIn f a bs=.ok []) : cacheNotesIn f b bs=.ok [] := by
  let select (v : RuntimeNoteArea) (k : Nat) (r n d : Span) : Option RuntimeCacheNote :=
    if k == nixCacheNoteType.toNat && n.bytes bs == nixCacheOwner then
      some ⟨v.segment,v.area,⟨v.area.pos+r.pos,r.len⟩,⟨v.area.pos+d.pos,d.len⟩⟩ else none
  have eq : (recordsIn f a bs (select a)).map List.isEmpty=(recordsIn f b bs (select b)).map List.isEmpty := by
    unfold recordsIn
    rw [len,align]
    cases need _ "invalid runtime NOTE window" with
    | error _ => rfl
    | ok _ => exact nilWalk _ _ _ _ _ (fun k r n d => by dsimp [select]; split <;> rfl) _ _ [] [] rfl
  change (do let notes ← recordsIn f a bs (select a); need (a.sharedOrigin || notes.isEmpty) _; pure notes)=_ at old
  change (do let notes ← recordsIn f b bs (select b); need (b.sharedOrigin || notes.isEmpty) _; pure notes)=_
  generalize hx : recordsIn f a bs (select a) = x at old
  generalize hy : recordsIn f b bs (select b) = y
  rw [hx,hy] at eq
  cases x <;> simp [Bind.bind,Except.bind,Pure.pure,Except.pure,need] at old
  rename_i oldNotes
  have empty : oldNotes=[] := by cases h : a.sharedOrigin <;> cases oldNotes <;> simp_all
  subst oldNotes
  cases y with
  | error e => contradiction
  | ok ys => cases ys <;> simp_all [Except.map,need,Bind.bind,Except.bind,Pure.pure,Except.pure]
end CacheRights
