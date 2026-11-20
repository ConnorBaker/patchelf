import TracedCallbacks
import PrintedHeader
import MappedElection
namespace Patchelf.Elf.ClassView
open StoredNeeded

private theorem okIf (p : Prop) [Decidable p] (a b : Except ε α) :
    (if p then a else b).isOk = (if p then a.isOk else b.isOk) := by split <;> rfl
private theorem strides (seen : viewTables hdr size p s = .ok v) (id : identify hdr = .ok f) :
    f.field hdr f.header 0 .phentsize = f.program.size ∧
    f.field hdr f.header 0 .shentsize = f.sectionTable.size := by
  unfold viewTables at seen
  rw [id] at seen
  dsimp only [bind,Except.bind,pure,Except.pure] at seen
  by_cases pOk : (f.field hdr f.header 0 .phentsize == f.program.size) = true
  · by_cases sOk : (f.field hdr f.header 0 .shentsize == f.sectionTable.size) = true
    · exact ⟨eq_of_beq pOk,eq_of_beq sOk⟩
    · rw [if_neg sOk] at seen
      have bad := congrArg Except.isOk seen
      simp only [okIf] at bad
      simp [Except.isOk,Except.toBool] at bad
  · rw [if_neg pOk] at seen
    have bad := congrArg Except.isOk seen
    simp only [okIf] at bad
    simp [Except.isOk,Except.toBool] at bad
private theorem header_direct (original : identify src = .ok f) (elected : identify hdr = .ok f)
    (complete : f.header.size ≤ hdr.size) (fits : f.header.size ≤ src.size)
    (same : ∀ k, f.field hdr f.header 0 k = f.field src f.header 0 k) :
    viewTables hdr src.size (fun g => g.field src g.program) (fun g => g.field src g.sectionTable) = view src := by
  unfold view
  simp only [viewTables,original,elected,bind,Except.bind,if_pos complete,if_pos fits,same]
theorem traced_view (run : (tables src.size).run src = .ok ((v,p,s),ss)) : view src = .ok v := by
  simp only [tables,bind_read,fetch,lift_read,guardQ,Pure.pure,give,Except.ok.injEq,
    Prod.mk.injEq] at run
  obtain ⟨v0,xs0,ys0,first0,h0,join0⟩ := run
  obtain ⟨f,xs1,ys1,first1,h1,join1⟩ := h0
  obtain ⟨hdr,xs2,ys2,first2,h2,join2⟩ := h1
  obtain ⟨v3,xs3,ys3,first3,h3,join3⟩ := h2
  obtain ⟨progs,xs4,ys4,first4,h4,join4⟩ := h3
  obtain ⟨sects,xs5,ys5,first5,h5,join5⟩ := h4
  obtain ⟨out,xs6,ys6,got,h6,join6⟩ := h5
  obtain ⟨_,_,_,programFit,⟨rfl,rfl⟩,rfl⟩ := first4
  obtain ⟨_,_,_,sectionFit,⟨rfl,rfl⟩,rfl⟩ := first5
  have whole : identify src = .ok f := by
    have id := first1.1
    rw [←first0.1] at id
    simpa only [Span.bytes,Nat.zero_add,identify_prefix (show 7 ≤ 16 by decide)] using id
  have seven : 7 ≤ f.header.size := by cases f with | mk w e => cases w <;> cases e <;> decide
  have ident : identify hdr = .ok f := by
    rw [←first2.1]; simpa only [Span.bytes,Nat.zero_add,identify_prefix seven] using whole
  have needb {b : Bool} {reason val} (ok : need b reason = .ok val) : b = true := by cases b <;> simp_all [need]
  have hdrSize := eq_of_beq (needb first3.1)
  have hdrBound : f.header.size ≤ src.size := by
    rw [←first2.1] at hdrSize
    simp only [Span.bytes,ByteArray.size_extract,Nat.zero_add,Nat.sub_zero] at hdrSize
    omega
  have fields (k) : f.field hdr f.header 0 k = f.field src f.header 0 k := by
    rw [←first2.1]; exact f.field_bytes src f.header 0 (by simpa using hdrBound) k
  have geometry := strides got.1 ident
  have programBound := needb programFit.1
  have sectionBound := needb sectionFit.1
  have direct := header_direct whole ident (Nat.le_of_eq hdrSize.symm) hdrBound fields
  have callbacks := traced_callbacks ident geometry.1 geometry.2 (by simpa only [Span.within,decide_eq_true_eq] using programBound) (by simpa only [Span.within,decide_eq_true_eq] using sectionBound)
  exact direct.symm.trans (callbacks.symm.trans (got.1.trans (congrArg Except.ok h6.1.1)))
end Patchelf.Elf.ClassView
#print axioms Patchelf.Elf.ClassView.traced_view
