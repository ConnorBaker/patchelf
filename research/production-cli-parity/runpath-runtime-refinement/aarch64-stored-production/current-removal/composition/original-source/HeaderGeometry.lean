import Tables
import Choice
import StockBound
import Patchelf.Elf.StoredRunpathReader
namespace Patchelf.Elf.ClassView.StoredRunpath
open StoredNeeded
private theorem equal_span {x y : Span} (yes : (x == y) = true) : x = y := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  change (a == c && b == d) = true at yes
  obtain ⟨rfl,rfl⟩ := by simpa using yes
  rfl

theorem header_geometry (run : (header size).run src = .ok (h,ss)) :
    h.v.ehdr ∈ ss ∧ h.v.pht ∈ ss ∧ h.v.sht ∈ ss ∧ h.dyn.file.pos + h.dyn.file.len ≤ size := by
  unfold header at run
  rw [bind_read] at run
  obtain ⟨⟨v,prog,sh⟩,start,tail,source,rest,rfl⟩ := run
  have roots := selected_tables source
  simp only [bind_read,lift_read,guardQ,Pure.pure,give] at rest
  obtain ⟨v0,xs0,ys0,first0,h0,join0⟩ := rest
  obtain ⟨v1,xs1,ys1,first1,h1,join1⟩ := h0
  obtain ⟨v2,xs2,ys2,first2,h2,join2⟩ := h1
  obtain ⟨v3,xs3,ys3,first3,h3,join3⟩ := h2
  obtain ⟨v4,xs4,ys4,first4,h4,join4⟩ := h3
  obtain ⟨v5,xs5,ys5,first5,h5,join5⟩ := h4
  obtain ⟨v6,xs6,ys6,first6,h6,join6⟩ := h5
  obtain ⟨d,atD,chosen⟩ := uniqueIndex_matches first6.1
  rw [atD] at h6
  cases atPool : v.sections[d.link]? with
  | none => simp [atPool,fail] at h6
  | some pool =>
    simp [atPool] at h6
    rw [← h6.1]
    have fileEq : d.file = v3 := equal_span (Bool.and_eq_true_iff.mp chosen).2
    exact ⟨List.mem_append_left _ roots.1,List.mem_append_left _ roots.2.1,
      List.mem_append_left _ roots.2.2,fileEq ▸ (backing_extent first3.1)⟩
end Patchelf.Elf.ClassView.StoredRunpath
