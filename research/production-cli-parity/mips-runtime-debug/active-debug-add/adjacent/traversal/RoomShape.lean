import Patchelf.Elf.ClassPathSlot
import OldFields
open Patchelf.Elf
namespace Patchelf.Elf.ClassView.DebugCapacityProof
theorem wideShape (v : View) (d p : Section)
    (h : v.debugRoom b d p = .ok (wide,w,ss)) :
    wide = ⟨d.file.pos,d.file.len+v.format.dynamic.size⟩ ∧ wide.within b.size = true := by
  unfold View.debugRoom at h
  simp only [need,bind,Except.bind,pure,Except.pure] at h
  repeat' first | split at h | contradiction
  all_goals simp_all
theorem sourceExtent (f : Format) (s : Span) (h : f.rows b s = .ok old) :
    s.within b.size = true ∧ s.len % f.dynamic.size = 0 := by
  unfold Format.rows at h
  dsimp only at h
  split at h <;> try contradiction
  rename_i pos
  simp_all
end Patchelf.Elf.ClassView.DebugCapacityProof
