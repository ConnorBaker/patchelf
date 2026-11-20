import Patchelf.Elf.ResolutionCache
namespace Patchelf.Elf.ResolutionCache
open Reader Writer Encoder
/-- Exactly the original scalar cells outside the two index columns. -/
def RowFrame (a b : ByteArray) : Prop := b.size = a.size ∧
  ∀ p, p+4 ≤ a.size → p+4 ≤ 40 ∨ 48 ≤ p → readU32 b p = readU32 a p
private theorem frame_splice (a : ByteArray) (p : Nat) (word : UInt32)
    (room : 48 ≤ a.size) (column : p = 40 ∨ p = 44) :
    RowFrame a (splice a p (writeU32 word)) := by
  refine ⟨splice_size _ _ _,?_⟩
  intro q fits apart
  apply readU32_splice_disjoint a p _ (by rcases column with rfl|rfl <;> simp <;> omega) q fits
  rcases column with rfl|rfl <;> rcases apart with before|after <;> simp <;> omega
private theorem frame_trans (a b c : ByteArray) (ab : RowFrame a b) (bc : RowFrame b c) :
    RowFrame a c := by
  refine ⟨bc.1.trans ab.1,?_⟩
  intro p fit apart
  exact (bc.2 p (by rw [ab.1]; exact fit) apart).trans (ab.2 p fit apart)

theorem compactRow_frame (e : ElfFile) (src row : ByteArray) (note start : Nat)
    (room : 48 ≤ row.size) (ok : Bool) (out : ByteArray)
    (run : compactRow e src row note start = .ok (ok,out)) : RowFrame row out := by
  let adjust := fun (i : UInt32) => if i.toNat == note then 0 else if i.toNat > note then i-1 else i
  let linked := splice row 40 (writeU32 (adjust (readU32 row 40)))
  have first : RowFrame row linked := frame_splice row 40 _ room (Or.inl rfl)
  have both : RowFrame row (splice linked 44 (writeU32 (adjust (readU32 row 44)))) :=
    frame_trans row linked _ first (frame_splice linked 44 _ (by rw [first.1];exact room) (Or.inr rfl))
  simp only [compactRow,pure_bind] at run
  split at run
  · cases run
  · skip
    split at run
    · simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at run
      exact run.2 ▸ both
    · skip
      split at run
      · simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at run
        exact run.2 ▸ first
      · simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at run
        exact run.2 ▸ both

theorem RowFrame.read64 (frame : RowFrame a b) (fit : p+8 ≤ a.size)
    (apart : p+8 ≤ 40 ∨ 48 ≤ p) : readU64 b p = readU64 a p := by
  unfold readU64
  rw [frame.2 p (by omega) (by omega),frame.2 (p+4) (by omega) (by omega)]

/-- The link column always follows the production adjustment, independently of row kind. -/
theorem compactRow_link (e : ElfFile) (src row : ByteArray) (note start : Nat)
    (room : 48 ≤ row.size) (ok : Bool) (out : ByteArray)
    (run : compactRow e src row note start = .ok (ok,out)) :
    readU32 out 40 = (if (readU32 row 40).toNat == note then 0
      else if (readU32 row 40).toNat > note then readU32 row 40-1 else readU32 row 40) := by
  let adjust := fun (i : UInt32) => if i.toNat == note then 0 else if i.toNat > note then i-1 else i
  let linked := splice row 40 (writeU32 (adjust (readU32 row 40)))
  have one : readU32 linked 40 = adjust (readU32 row 40) := by
    rw [readU32_splice_at_off_inside row 40 _ (by simp;omega) 40 (by omega) (by simp),Nat.sub_self,readU32_writeU32]
  have two : readU32 (splice linked 44 (writeU32 (adjust (readU32 row 44)))) 40 = adjust (readU32 row 40) := by
    rw [readU32_splice_disjoint linked 44 _ (by simp [linked,splice_size];omega) 40
      (by simp [linked,splice_size];omega) (by omega)]
    exact one
  simp only [compactRow,pure_bind] at run
  split at run
  · cases run
  · split at run
    · simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at run
      exact run.2 ▸ two
    · split at run
      · simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at run
        exact run.2 ▸ one
      · simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at run
        exact run.2 ▸ two
end Patchelf.Elf.ResolutionCache
#print axioms Patchelf.Elf.ResolutionCache.compactRow_frame
