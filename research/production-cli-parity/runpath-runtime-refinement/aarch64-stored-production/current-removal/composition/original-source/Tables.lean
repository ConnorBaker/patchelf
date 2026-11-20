import Trace
import TablePost
import Origin
namespace Patchelf.Elf.StoredNeeded
open ClassView
theorem selected_tables (run : (tables size).run src = .ok ((v,p,s),ss)) :
    v.ehdr ∈ ss ∧ v.pht ∈ ss ∧ v.sht ∈ ss := by
  simp only [tables,bind_read,fetch,lift_read,guardQ,Pure.pure,give,Except.ok.injEq,
    Prod.mk.injEq] at run
  obtain ⟨v0,xs0,ys0,first0,h0,join0⟩ := run
  obtain ⟨v1,xs1,ys1,first1,h1,join1⟩ := h0
  obtain ⟨v2,xs2,ys2,first2,h2,join2⟩ := h1
  obtain ⟨v3,xs3,ys3,first3,h3,join3⟩ := h2
  obtain ⟨v4,xs4,ys4,first4,h4,join4⟩ := h3
  obtain ⟨v5,xs5,ys5,first5,h5,join5⟩ := h4
  obtain ⟨v6,xs6,ys6,first6,h6,join6⟩ := h5
  obtain ⟨_,_,_,⟨_,rfl⟩,⟨_,rfl⟩,rfl⟩ := first4
  obtain ⟨_,_,_,⟨_,rfl⟩,⟨_,rfl⟩,rfl⟩ := first5
  have fixed : ∀ f : Format, 7 ≤ f.header.size := by
    intro ⟨w,e⟩; cases w <;> cases e <;> decide
  have ident : identify src = .ok v1 := by
    have result := first1.1
    rw [← first0.1] at result
    simpa only [Span.bytes,Nat.zero_add,identify_prefix (show 7 ≤ 16 by decide)] using result
  have wideId : identify v2 = .ok v1 := by
    rw [← first2.1]
    simpa only [Span.bytes,Nat.zero_add,identify_prefix (fixed v1)] using ident
  have coords := Prod.mk.inj (view_geometry wideId first6.1)
  have both := Prod.mk.inj coords.2
  rw [← h6.1.1,coords.1,both.1,both.2]
  simp [join0,join1,join2,join3,join4,join5,join6,← first0.2,first1.2,← first2.2,first3.2,
    first6.2,← h6.2,Format.tableSpans]
end Patchelf.Elf.StoredNeeded
