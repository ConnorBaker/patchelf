import ImageLaw
open Patchelf Elf ClassView Fields
namespace Fields.Objects

/-- Each write that reaches the observed byte must give it the original selected value.
This sufficient condition permits an equal-value overlap. -/
def Permits (f : Format) (a : Assignment) (j : Nat) (want : Option UInt8) : Prop :=
  j < a.span.pos ∨ a.span.pos+a.span.len ≤ j ∨ ∃ i : Fin a.span.len,
    j=a.span.pos+f.digit a.span.len i.val ∧ some ((a.value >>> (8*i.val)).toUInt8)=want

theorem editsKeep (f : Format) (es : List Assignment) (b : ByteArray) (j : Nat)
    (fit : ∀ a∈es, Fits a.schema a.base b.size a.slot a.value)
    (rights : ∀ a∈es, Permits f a j b[j]?) (apply : applyEdits f b es=.ok next) :
    next[j]?=b[j]? := by
  induction es generalizing b with
  | nil => cases apply; rfl
  | cons a tail ih =>
    obtain ⟨mid,put,sz,_,digits,apart⟩ := scalar f b a.schema a.base a.slot a.value (fit a (by simp))
    have one : mid[j]?=b[j]? := by
      rcases rights a (by simp) with lo|hi|⟨i,atByte,same⟩
      · exact apart j (.inl lo)
      · exact apart j (.inr hi)
      · rw [atByte]; exact (digits i i.isLt).trans (atByte ▸ same)
    have rest : applyEdits f mid tail=.ok next := by simpa [applyEdits,List.foldlM_cons,put,bind,Except.bind] using apply
    exact (ih mid (fun x hx => sz ▸ fit x (by simp [hx])) (fun x hx => one ▸ rights x (by simp [hx])) rest).trans one

def Window (p : PlacementImage) (m : Move) (es : List Assignment) (q : Span) : Prop :=
  q.pos+q.len ≤ p.staged.size ∧ (q.pos+q.len ≤ p.cut ∨ p.cut ≤ q.pos) ∧ Apart (Surfaced p q) m.file ∧
    ∀ a∈es, Apart a.span q ∨ ∀ i : Fin q.len, Permits p.format a (q.pos+i.val) p.staged[q.pos+i.val]?

theorem window (p : PlacementImage) (m : Move) (es : List Assignment) (hp : Profile p m es)
    (em : p.emit=.ok out) (q : Span) (h : Window p m es q) :
    (Surfaced p q).bytes out=q.bytes p.staged := by
  obtain ⟨b,staged,size,_,_⟩ := effect p.format p.staged es hp.fields
  have actual : p.emit=.ok (copyPool m.payload (splice b p.cut p.advance) m.file.pos) := by
    unfold PlacementImage.emit PlacementWrites.apply
    rw [hp.words,List.foldlM_map]
    simp only [beq_iff_eq]
    change (do let buf ← applyEdits p.format p.staged es
               pure (p.moves.foldl (init := splice buf p.cut p.advance) fun acc (z : Move) =>
                 z.payload.copySlice 0 acc z.file.pos z.file.len))=_
    rw [staged,hp.moves]; simp [copyPool,hp.length,Array.foldl]; rfl
  rw [actual] at em; cases em
  obtain ⟨inside,side,sep,allowed⟩ := h
  have mid := splice_size b p.cut p.advance (size ▸ hp.cut)
  have fit : m.file.pos+m.payload.size≤(splice b p.cut p.advance).size := by rw [mid,size]; exact hp.fit
  have dest : (Surfaced p q).pos+q.len ≤ (copyPool m.payload (splice b p.cut p.advance) m.file.pos).size := by
    rw [copy_size _ _ _ fit,mid,size]; unfold Surfaced physical; dsimp; split <;> omega
  apply (ByteArray.extract_eq_extract_iff_getElem dest inside).mpr
  intro i hi
  have aff : (Surfaced p q).pos+i=physical p.cut p.advance (q.pos+i) := by
    unfold Surfaced physical; dsimp; split <;> split <;> omega
  have outside : (Surfaced p q).pos+i<m.file.pos ∨ m.file.pos+m.payload.size≤(Surfaced p q).pos+i := by
    have l : (Surfaced p q).len=q.len := rfl
    unfold Apart at sep; rw [hp.length] at sep; omega
  have saved := editsKeep p.format es p.staged (q.pos+i) hp.fields (fun a ha => by
    rcases allowed a ha with disjoint|yes
    · unfold Apart at disjoint; unfold Permits; omega
    · exact yes ⟨i,hi⟩) staged
  have atByte := (copy_frame _ _ _ _ fit outside).trans
    (aff ▸ (splice_byte b p.cut p.advance _ (size ▸ hp.cut) (by omega)).trans saved)
  have left : (Surfaced p q).pos+i<(copyPool m.payload (splice b p.cut p.advance) m.file.pos).size := by omega
  have right : q.pos+i<p.staged.size := by omega
  simpa only [getElem?_pos (copyPool m.payload (splice b p.cut p.advance) m.file.pos) ((Surfaced p q).pos+i) left, getElem?_pos p.staged (q.pos+i) right,
    Option.some.injEq] using atByte

end Fields.Objects
