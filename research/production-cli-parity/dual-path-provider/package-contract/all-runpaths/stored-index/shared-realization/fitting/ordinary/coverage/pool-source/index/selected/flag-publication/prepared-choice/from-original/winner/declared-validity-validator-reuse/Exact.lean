import Geo

namespace Patchelf.Elf.Geometry

theorem support_exact (e : ElfFile) (s : Bool × Bool) (empty : Bool) (d p : Option StringTable) :
    Geometry.validateElfFileWithSupport e s empty d p = Elf.validateElfFileWithSupport e s empty d p := by
  rcases s with ⟨a,b⟩
  by_cases h : e.IsValid d p <;> cases a <;> cases b <;>
    simp [Geometry.validateElfFileWithSupport, Elf.validateElfFileWithSupport, validateLayoutWithSupport, h] <;> rfl

theorem file_exact (e : ElfFile) (empty : Bool) (d p : Option StringTable) :
    Geometry.validateElfFile e empty d p = Elf.validateElfFile e empty d p :=
  support_exact ..

theorem image_exact (bs : ByteArray) (e : ElfFile) (empty : Bool) (d p : Option StringTable) :
    Geometry.validateImageSections bs e empty d p = Elf.validateImageSections bs e empty d p := by
  unfold Geometry.validateImageSections declaredSectionSupport Elf.validateImageSections
  dsimp only
  split <;> simp [support_exact, bind, Except.bind]

theorem bytes_exact (bs : ByteArray) : Geometry.validateBytes bs = Elf.validateBytes bs := by
  unfold Geometry.validateBytes Elf.validateBytes
  cases h : parse bs with
  | error err => rfl
  | ok pe =>
    dsimp only
    rw [← image_exact]
    unfold Geometry.validateImageSections
    cases declaredSectionSupport bs pe.elf <;> simp [bind, Except.bind, Geometry.validateElfFileWithSupport, pe.isValid]

theorem pools_exact (bs : ByteArray) (d s : Nat) :
    Geometry.validateBytesAtPools bs d s = Elf.validateBytesAtPools bs d s := by
  unfold Geometry.validateBytesAtPools Elf.validateBytesAtPools
  simp only [image_exact]
  rfl

#print axioms support_exact
#print axioms file_exact
#print axioms image_exact
#print axioms bytes_exact
#print axioms pools_exact

end Patchelf.Elf.Geometry
