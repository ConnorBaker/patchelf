import Previous
namespace Patchelf.Elf.FileTrailer

/-- The change is confined to shrinking an edited, trailer-free body with no
    populated original holes. Every other caller receives the same result and error. -/
theorem restore_eq_selected (src : ByteArray) (old : ElfFile) (parts : Input) (body : ByteArray)
    (sufficient : (parts.holes.filter (hasData src)).isEmpty = true → parts.body.size=src.size →
      src.size ≤ body.size) : restore src old parts body = selectedRestore src old parts body := by
  unfold restore selectedRestore
  dsimp only
  by_cases h : (parts.holes.filter (hasData src)).isEmpty = true ∧ parts.body.size=src.size
  · simp only [h.1, h.2, BEq.rfl, Bool.true_and, sufficient h.1 h.2, decide_true]
  · have no : ((parts.holes.filter (hasData src)).isEmpty && parts.body.size == src.size) = false := by
      simpa using h
    simp only [no, Bool.false_and]
end Patchelf.Elf.FileTrailer
