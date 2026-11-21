import Prior
open Patchelf Elf ClassView
namespace Fields
def Assignment.write (a : Assignment) := PlacementWrite.word a.schema a.base a.slot a.value

theorem splice_size (b : ByteArray) (cut d : Nat) (within : cut ≤ b.size) :
    (splice b cut d).size = b.size + d := by
  unfold splice
  split
  · rename_i h; simp [h]
  · have nz : (ByteArray.mk (Array.replicate d 0)).size = d := by simp [ByteArray.size]
    simp only [ByteArray.size_append,ByteArray.size_extract,nz]
    omega

def Query (p : PlacementImage) (m : Move) (es : List Assignment) (q : Span) :=
  q.pos+q.len ≤ p.cut ∧ q.pos+q.len ≤ m.file.pos ∧ ∀ a∈es, compatible a q

structure Profile (p : PlacementImage) (m : Move) (es : List Assignment) : Prop where
  words : p.operations.writes.toList = es.map Assignment.write
  moves : p.moves = #[m]
  length : m.file.len = m.payload.size
  cut : p.cut ≤ p.staged.size
  fit : m.file.pos+m.payload.size ≤ p.staged.size+p.advance
  fields : ∀ a∈es, Fits a.schema a.base p.staged.size a.slot a.value

def Surfaced (p : PlacementImage) (q : Span) : Span := ⟨physical p.cut p.advance q.pos,q.len⟩

def Frame (p : PlacementImage) (m : Move) (es : List Assignment) (q : Span) :=
  q.pos+q.len ≤ p.staged.size ∧ (q.pos+q.len ≤ p.cut ∨ p.cut ≤ q.pos) ∧
    Apart (Surfaced p q) m.file ∧ ∀ a∈es, Apart a.span q

theorem image (p : PlacementImage) (m : Move) (es : List Assignment) (h : Profile p m es) :
    ∃ out, p.emit=.ok out ∧ out.size=p.staged.size+p.advance ∧ m.file.bytes out=m.payload ∧
    (∀ q, Query p m es q → p.format.read out q.pos q.len=readEdits p.staged p.format es q) ∧
    ∀ q, Frame p m es q → (Surfaced p q).bytes out=q.bytes p.staged := by
  obtain ⟨b,staged,sz,rd,kept⟩ := effect p.format p.staged es h.fields
  let mid := splice b p.cut p.advance
  have nmid : mid.size=p.staged.size+p.advance := (splice_size _ _ _ (sz ▸ h.cut)).trans (congrArg (· + p.advance) sz)
  have fits : m.file.pos+m.payload.size ≤ mid.size := nmid ▸ h.fit
  let out := copyPool m.payload mid m.file.pos
  have emit : p.emit=.ok out := by
    unfold PlacementImage.emit PlacementWrites.apply
    rw [h.words,List.foldlM_map]
    simp only [beq_iff_eq]
    change (do let buf ← applyEdits p.format p.staged es
               pure (p.moves.foldl (init := splice buf p.cut p.advance) fun x (z : Move) =>
                 z.payload.copySlice 0 x z.file.pos z.file.len))=_
    rw [staged,h.moves]
    simp [out,mid,copyPool,h.length,Array.foldl]
    rfl
  have osz : out.size=p.staged.size+p.advance := (copy_size _ _ _ fits).trans nmid
  refine ⟨out,emit,osz,?_,?_,?_⟩
  · have pool := copied_pool m.payload mid m.file.pos (by omega)
    simpa only [Span.bytes,h.length,out] using pool
  · intro q ⟨pre,payload,legal⟩
    rw [← rd q legal]
    apply read_frame
    intro i hi
    have lo : q.pos+i < p.cut := by omega
    have old : q.pos+i < b.size := by have z := h.cut; omega
    have sp := splice_byte b p.cut p.advance (q.pos+i) (sz ▸ h.cut) old
    exact (copy_frame m.payload mid m.file.pos (q.pos+i) fits (Or.inl (by omega))).trans (by simpa only [physical,if_pos lo] using sp)
  · intro q ⟨inside,side,apart,unchanged⟩
    have dest : (Surfaced p q).pos+q.len ≤ out.size := by
      rw [osz]; unfold Surfaced physical; split <;> simp <;> omega
    apply (ByteArray.extract_eq_extract_iff_getElem dest inside).mpr
    intro i hi
    have affine : (Surfaced p q).pos+i=physical p.cut p.advance (q.pos+i) := by
      unfold Surfaced physical; dsimp; split <;> split <;> omega
    have sep : (Surfaced p q).pos+i<m.file.pos ∨ m.file.pos+m.payload.size≤(Surfaced p q).pos+i := by
      have l : (Surfaced p q).len=q.len := rfl
      unfold Apart at apart; rw [h.length] at apart; omega
    have outside : ∀ a∈es, q.pos+i<a.span.pos ∨ a.span.pos+a.span.len≤q.pos+i := by
      intro a ha; have separate := unchanged a ha; unfold Apart at separate; omega
    have atByte := (copy_frame m.payload mid m.file.pos _ fits sep).trans
      ((affine ▸ splice_byte b p.cut p.advance (q.pos+i) (sz ▸ h.cut) (by omega)).trans (kept _ outside))
    change out[(Surfaced p q).pos+i]?=p.staged[q.pos+i]? at atByte
    simpa only [getElem?_pos out ((Surfaced p q).pos+i) (by omega),getElem?_pos p.staged (q.pos+i) (by omega),Option.some.injEq] using atByte
end Fields
#print axioms Fields.image
