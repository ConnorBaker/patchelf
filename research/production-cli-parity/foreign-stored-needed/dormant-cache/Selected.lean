import Patchelf.Elf.ResolutionCache
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.ResolutionCache

namespace DormantReview

private theorem bytes_eq {a b : ByteArray} (h : (a != b) ≠ true) : a = b := by
  cases a with | mk a =>
    cases b with | mk b =>
      change (!(a == b)) ≠ true at h
      congr 1
      exact eq_of_beq (by simpa using h)

theorem selected {src desc : ByteArray} {e : ElfFile} {idx : Nat} {v : View} {p : Dormant}
    (plan : dormant src e idx desc = .ok (v,p)) :
    ClassView.view src = .ok v ∧
    ∃ areas, runtimeNoteAreas v src.size (activatedProgram v src p.row p.size) = .ok areas ∧
      RuntimeNoteArea.readAll v.format src areas = .ok [p.note] ∧
      p.note.descriptor.bytes src = desc := by
  simp only [dormant, Bind.bind, Except.bind, pure, Except.pure, throw] at plan
  repeat' first | split at plan | contradiction | cases plan
  refine ⟨by assumption, _, by assumption, by assumption, ?_⟩
  apply bytes_eq
  simp_all only [Bool.or_eq_true, not_or, ne_eq]
  grind
end DormantReview
