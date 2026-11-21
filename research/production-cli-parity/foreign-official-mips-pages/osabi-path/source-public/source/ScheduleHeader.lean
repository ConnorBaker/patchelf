import GroupSource
open Patchelf Elf ClassView
namespace OsAbiCheck
theorem Result.originalMachine (s : Result src text force code) :
    let f := Format.mk false (src[5]? == some 2)
    f.field src f.header 0 .machine = 8 := by
  have h := s.p.mips
  simp only [linuxMips32,Bool.and_eq_true,beq_iff_eq] at h
  have cell := h.2
  rw [assigned src code s.h.fit 5, if_neg (by decide)] at cell
  exact (field_header _ src code s.h.fit .machine (by intro bad; cases bad)).symm.trans cell
end OsAbiCheck
