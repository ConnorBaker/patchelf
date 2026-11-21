import ImageLaw
open Patchelf Elf ClassView
namespace Fields
def ScalarWindow (p : PlacementImage) (m : Move) (es : List Assignment) (q : Span) :=
  q.pos+q.len ≤ p.staged.size ∧ (q.pos+q.len ≤ p.cut ∨ p.cut ≤ q.pos) ∧
    Apart (Surfaced p q) m.file ∧ ∀ a∈es, compatible a q

private theorem fold_same (xs : List α) (init : β) {a b : β → α → β}
    (agree : ∀ i ∈ xs, ∀ acc, a acc i = b acc i) : xs.foldl a init = xs.foldl b init := by
  induction xs generalizing init with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.foldl_cons,agree i (by simp)]
    exact ih _ (fun j hj => agree _ (by simp [hj]))

private theorem shiftedRead (f : Format) (a b : ByteArray) (u v w : Nat)
    (same : ∀ i < w, a[u+i]?=b[v+i]?) : f.read a u w=f.read b v w := by
  unfold Format.read
  simp only [pure_bind,Std.Legacy.Range.forIn_eq_forIn_range',List.forIn_pure_yield_eq_foldl,
    Std.Legacy.Range.size,Nat.sub_zero,Nat.add_one_sub_one,Nat.div_one,←List.range_eq_range']
  apply congrArg Id.run
  apply congrArg pure
  apply fold_same
  intro k hk z
  have inw := List.mem_range.mp hk
  have j : f.digit w (w-1-k)<w := by unfold Format.digit; split <;> omega
  rw [same _ j]

theorem column (p : PlacementImage) (m : Move) (es : List Assignment) (hp : Profile p m es)
    (emitted : p.emit=.ok out) (q : Span) (hq : ScalarWindow p m es q) :
    p.format.read out (Surfaced p q).pos q.len=readEdits p.staged p.format es q := by
  obtain ⟨b,staged,size,read,_⟩ := effect p.format p.staged es hp.fields
  have actual : p.emit = .ok (copyPool m.payload (splice b p.cut p.advance) m.file.pos) := by
    unfold PlacementImage.emit PlacementWrites.apply
    rw [hp.words,List.foldlM_map]
    simp only [beq_iff_eq]
    change (do let buf ← applyEdits p.format p.staged es
               pure (p.moves.foldl (init := splice buf p.cut p.advance) fun acc (z : Move) =>
                 z.payload.copySlice 0 acc z.file.pos z.file.len))=_
    rw [staged,hp.moves]
    simp [copyPool,hp.length,Array.foldl]
    rfl
  rw [actual] at emitted; cases emitted
  obtain ⟨inside,side,apart,legal⟩ := hq
  rw [← read q legal]
  apply shiftedRead
  intro i hi
  have affine : (Surfaced p q).pos+i=physical p.cut p.advance (q.pos+i) := by
    unfold Surfaced physical; dsimp; split <;> split <;> omega
  have sep : (Surfaced p q).pos+i<m.file.pos ∨ m.file.pos+m.payload.size≤(Surfaced p q).pos+i := by
    have len : (Surfaced p q).len=q.len := rfl
    unfold Apart at apart; rw [hp.length] at apart; omega
  have fit : m.file.pos+m.payload.size≤(splice b p.cut p.advance).size := by
    rw [splice_size _ _ _ (size ▸ hp.cut),size]; exact hp.fit
  exact (copy_frame _ _ _ _ fit sep).trans (affine ▸ splice_byte b p.cut p.advance _ (size ▸ hp.cut) (by omega))
end Fields
#print axioms Fields.column
