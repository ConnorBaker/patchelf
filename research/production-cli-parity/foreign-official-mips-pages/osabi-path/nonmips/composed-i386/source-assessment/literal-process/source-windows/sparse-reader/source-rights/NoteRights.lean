import Patchelf.Elf.ClassCacheNotes
open Patchelf Elf ClassView
namespace CacheRights
/-- Follow the original header lengths; only a possible cache owner needs spelling support. -/
def headers (f : Format) (old fresh : ByteArray) (align : Nat → Nat) (p : Nat) : Nat → Bool
  | 0 => true
  | n+1 =>
    if old.size < p+12 then true else
    let ns := f.read old p 4
    let ds := f.read old (p+4) 4
    let tag := f.read old (p+8) 4
    let name : Span := ⟨p+12,ns⟩
    let after := p+align (12+ns)+ds
    f.read fresh p 4 == ns && f.read fresh (p+4) 4 == ds &&
      (if name.pos+ns>old.size || after>old.size then true else
       f.read fresh (p+8) 4 == tag &&
       (tag != nixCacheNoteType.toNat || (!(name.bytes old == nixCacheOwner) && decide (name.bytes fresh = name.bytes old))) &&
       headers f old fresh align (min old.size (p+align (after-p))) n)
theorem originalHeaders (f : Format) (old fresh : ByteArray) (align : Nat → Nat) (n p : Nat)
    (h : headers f old fresh align p n=true) : headers f old old align p n=true := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [headers] at h ⊢
    split
    · rfl
    · rename_i room
      simp only [room,if_false,Bool.and_eq_true,beq_iff_eq] at h
      simp only [beq_self_eq_true,Bool.and_self,Bool.true_and]
      split
      · rfl
      · rename_i complete
        simp only [complete,Bool.false_eq_true,if_false,Bool.and_eq_true,beq_iff_eq] at h
        have next := ih _ h.2.2
        simp only [next, Bool.and_true,decide_true]
        have safe := h.2.1.2
        cases ht : (f.read old (p+8) 4 != nixCacheNoteType.toNat) <;> simp_all
private def pick (a : RuntimeNoteArea) (bs : ByteArray) (k : Nat) (r nm d : Span) : Option RuntimeCacheNote :=
  if k == nixCacheNoteType.toNat && nm.bytes bs == nixCacheOwner then
    some ⟨a.segment,a.area,⟨a.area.pos+r.pos,r.len⟩,⟨a.area.pos+d.pos,d.len⟩⟩ else none
private theorem emptyWalk (f : Format) (old fresh : ByteArray) (a : RuntimeNoteArea)
    (align : Nat → Nat) (n p : Nat) (size : fresh.size = old.size)
    (rights : headers f old fresh align p n = true) :
    recordsIn.walk f fresh (pick a fresh) align p [] n = .ok [] := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [recordsIn.walk.eq_2]
    simp only [headers,size] at rights ⊢
    split
    · rfl
    · rename_i room
      simp only [room,if_false,Bool.and_eq_true,beq_iff_eq] at rights
      obtain ⟨⟨nlen,dlen⟩,step⟩ := rights
      simp only [nlen,dlen]
      split
      · rfl
      · rename_i complete
        simp only [complete,Bool.false_eq_true,if_false,Bool.and_eq_true,beq_iff_eq] at step
        obtain ⟨⟨tag,safe⟩,next⟩ := step
        have miss : (f.read fresh (p+8) 4 == nixCacheNoteType.toNat &&
              (Span.mk (p+12) (f.read old p 4)).bytes fresh == nixCacheOwner) = false := by
          rw [tag]; by_cases same : f.read old (p+8) 4 = nixCacheNoteType.toNat
          · simp [same,Bool.and_eq_true] at safe
            rw [safe.2]; simp [same,safe.1]
          · simp [same]
        simpa only [pick,miss,Bool.false_eq_true,if_false] using ih _ next
theorem notesEmpty (f : Format) (old fresh : ByteArray) (a : RuntimeNoteArea)
    (size : fresh.size=old.size) (fit : fresh.size=a.area.len) (aligned : 4≤a.alignment)
    (rights : headers f old fresh (fun n => (n+a.alignment-1)/a.alignment*a.alignment)
        0 (old.size/12+1)=true) : cacheNotesIn f a fresh=.ok [] := by
  unfold cacheNotesIn recordsIn
  simp only [fit,beq_self_eq_true,aligned,decide_true,Bool.and_self,need,if_true,
    Bind.bind,Except.bind,Pure.pure,Except.pure]
  have h := emptyWalk f old fresh a _ (old.size/12+1) 0 size rights
  rw [← size,fit] at h
  unfold pick at h
  rw [h]
  simp
end CacheRights
