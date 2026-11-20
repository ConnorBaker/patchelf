import Patchelf.Elf.RuntimeNameCounts
open Patchelf.Elf Patchelf.Elf.ClassView

theorem rela64_single (f : Format) (bs : ByteArray) (one : bs.size / 24 = 1) :
    relaNameBound64 f bs =
      let info := f.read bs 8 8
      if info >>> 32 != 0 && !([0,256,1027,1032] : List Nat).contains (info % 2^32)
        then (info >>> 32)+1 else 0 := by
  simp only [relaNameBound64, one]
  simp
  by_cases h : f.read bs 8 8 >>> 32 ≠ 0 ∧ f.read bs 8 8 % 4294967296 ≠ 0 ∧
      f.read bs 8 8 % 4294967296 ≠ 256 ∧ f.read bs 8 8 % 4294967296 ≠ 1027 ∧
      f.read bs 8 8 % 4294967296 ≠ 1032
  · simp only [if_pos h]; rfl
  · simp only [if_neg h]; rfl

theorem rela64_empty (f : Format) (bs : ByteArray) (noRecords : bs.size / 24 = 0) :
    relaNameBound64 f bs = 0 := by
  simp only [relaNameBound64, noRecords]
  simp
#print axioms rela64_single
#print axioms rela64_empty
