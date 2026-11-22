import BeforeValidation

namespace Patchelf.Elf.Geometry

theorem support_exact (e : ElfFile) (s : Bool × Bool) (empty : Bool) (d p : Option StringTable) :
    Patchelf.Elf.validateElfFileWithSupport e s empty d p = BeforeValidation.validateElfFileWithSupport e s empty d p := by
  rcases s with ⟨a,b⟩
  by_cases h : e.IsValid d p <;> cases a <;> cases b <;>
    simp [Patchelf.Elf.validateElfFileWithSupport, BeforeValidation.validateElfFileWithSupport, validateLayoutWithSupport, h] <;> rfl

theorem file_exact (e : ElfFile) (empty : Bool) (d p : Option StringTable) :
    Patchelf.Elf.validateElfFile e empty d p = BeforeValidation.validateElfFile e empty d p :=
  support_exact ..

theorem image_exact (bs : ByteArray) (e : ElfFile) (empty : Bool) (d p : Option StringTable) :
    Patchelf.Elf.validateImageSections bs e empty d p = BeforeValidation.validateImageSections bs e empty d p := by
  unfold Patchelf.Elf.validateImageSections declaredSectionSupport BeforeValidation.validateImageSections
  dsimp only
  split <;> simp [support_exact, bind, Except.bind]

theorem bytes_exact (bs : ByteArray) : Patchelf.Elf.validateBytes bs = BeforeValidation.validateBytes bs := by
  unfold Patchelf.Elf.validateBytes BeforeValidation.validateBytes
  cases h : parse bs with
  | error err => rfl
  | ok pe =>
    dsimp only
    rw [← image_exact]
    unfold Patchelf.Elf.validateImageSections
    cases declaredSectionSupport bs pe.elf <;> simp [bind, Except.bind, Patchelf.Elf.validateElfFileWithSupport, pe.isValid]

theorem pools_exact (bs : ByteArray) (d s : Nat) :
    Patchelf.Elf.validateBytesAtPools bs d s = BeforeValidation.validateBytesAtPools bs d s := by
  unfold Patchelf.Elf.validateBytesAtPools BeforeValidation.validateBytesAtPools
  simp only [image_exact]
  rfl

#print axioms support_exact
#print axioms file_exact
#print axioms image_exact
#print axioms bytes_exact
#print axioms pools_exact

end Patchelf.Elf.Geometry
