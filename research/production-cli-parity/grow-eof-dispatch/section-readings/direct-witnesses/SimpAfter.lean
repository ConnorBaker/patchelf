import Patchelf.Elf.GrowEOF
open Patchelf.Elf Patchelf.Elf.Layout
example (e : ElfFile) : (growEOFWithFreshPtLoad none e).dynamic = e.dynamic := by
  exact (growEOFWithFreshPtLoad_sectionReads none e).dynamic
