import OriginalGeometry
import Patchelf.Elf.Parser
open Patchelf.Elf ClassView Reader
namespace Patchelf.Elf.ResolutionCache.Phases
theorem parsedHeaderView (src : ByteArray) (pe : ParsedElf) (parsed : parse src = .ok pe) :
    ∃ enough : 0+64 ≤ src.size, pe.elf.header = Decode.decodeHeader src 0 enough := by
  unfold parse at parsed
  cases img : parseImage src with
  | error _ => simp [img,bind,Except.bind] at parsed
  | ok elf =>
    simp only [img,bind,Except.bind] at parsed
    split at parsed
    · cases parsed
      unfold parseImage at img
      cases hr : Parse.parseHeader src with
      | error _ => simp [hr,bind,Except.bind] at img
      | ok h =>
        simp only [hr,bind,Except.bind,pure,Except.pure,Except.ok.injEq] at img
        subst elf
        unfold Parse.parseHeader at hr
        by_cases sz : src.size < Layout.ehdrSize
        · rw [dif_pos sz] at hr; contradiction
        rw [dif_neg sz] at hr
        simp only [] at hr
        repeat' first | contradiction | split at hr
        cases hr
        exact ⟨by have : Layout.ehdrSize = 64 := rfl; omega,rfl⟩
    · repeat' first | contradiction | split at parsed

theorem decodedSh (src : ByteArray) (pe : ParsedElf) (parsed : parse src = .ok pe) :
    pe.elf.header.shoff.val = (readU64 src 40).toNat := by
  obtain ⟨_,header⟩ := parsedHeaderView src pe parsed
  rw [header]
  rfl

theorem geometrySection (src : ByteArray) (e : ElfFile) (n : Nat) (rt : Option RuntimeCacheNote)
    (sel : geometry src e n rt = .ok g) :
    g.sh = e.header.shoff.val ∧ g.sh + e.sections.size * 64 ≤ src.size ∧ n < e.sections.size := by
  unfold geometry select at sel
  simp only [bind,Except.bind,pure,Except.pure] at sel
  repeat' split at sel <;> first | contradiction | skip
  cases sel
  have mem : ∃ q, e.sections[n]? = some q := ⟨_,by assumption⟩
  obtain ⟨q,hq⟩ := mem
  obtain ⟨inside, _⟩ := Array.getElem?_eq_some_iff.mp hq
  refine ⟨rfl,?_,inside⟩
  simp_all only [Bool.or_eq_true,decide_eq_true_eq,not_or,gt_iff_lt,Nat.not_lt] <;> omega
end Patchelf.Elf.ResolutionCache.Phases
