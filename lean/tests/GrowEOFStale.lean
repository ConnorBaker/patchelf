import Patchelf.Elf.GrowEOF
open Patchelf.Elf Patchelf.Elf.Layout

private def raw (off size : Nat) : Section :=
  ⟨0,6,⟨4096+off⟩,⟨off⟩,0,0,⟨1⟩,⟨0⟩,.raw ShType.SHT_PROGBITS (by decide) (ByteArray.mk (Array.replicate size 0))⟩
private def strings (off size : Nat) : Section :=
  {raw off size with flags := 2, content := .strtab ⟨ByteArray.mk (Array.replicate size 0)⟩}
private def file (header : ElfHeader) (sections : Array Section) : ElfFile :=
  ⟨{header with shoff := ⟨8192⟩},#[],sections⟩

-- A disjoint original, then forward metadata growth into fixed code.
example (header : ElfHeader) :
    sectionStale (file header #[strings 100 16,raw 132 16]) 0 (by simp [file]) = false := by rfl
example (header : ElfHeader) :
    sectionStale (file header #[strings 100 48,raw 132 16]) 0 (by simp [file]) = true ∧
    sectionStale (file header #[strings 100 48,raw 132 16]) 1 (by simp [file]) = false := by repeat' constructor <;> rfl
-- Array ordering does not decide ownership of the physical overrun.
example (header : ElfHeader) :
    sectionStale (file header #[raw 132 16,strings 100 48]) 0 (by simp [file]) = false ∧
    sectionStale (file header #[raw 132 16,strings 100 48]) 1 (by simp [file]) = true := by repeat' constructor <;> rfl
-- Growing later metadata cannot move the unchanged earlier code.
example (header : ElfHeader) :
    sectionStale (file header #[raw 100 16,strings 132 48,raw 164 16]) 0 (by simp [file]) = false ∧
    sectionStale (file header #[raw 100 16,strings 132 48,raw 164 16]) 1 (by simp [file]) = true ∧
    sectionStale (file header #[raw 100 16,strings 132 48,raw 164 16]) 2 (by simp [file]) = false := by exact ⟨rfl,rfl,rfl⟩
-- Existing equal-offset aliases are a tie-breaking layout case, not evidence
-- that a particular content grew: exactly the lower index moves.
example (header : ElfHeader) :
    sectionStale (file header #[raw 100 16,strings 100 16]) 0 (by simp [file]) = true ∧
    sectionStale (file header #[raw 100 16,strings 100 16]) 1 (by simp [file]) = false := by repeat' constructor <;> rfl
