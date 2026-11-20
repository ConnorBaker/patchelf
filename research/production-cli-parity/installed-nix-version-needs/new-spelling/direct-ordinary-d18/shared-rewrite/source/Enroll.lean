import TypedFrame
open Patchelf.Elf Patchelf.Elf.Adapter
namespace Patchelf.Research.FittingSlot
deriving instance DecidableEq for ElfIdent
deriving instance DecidableEq for ElfHeader
deriving instance DecidableEq for ProgramHeader
deriving instance DecidableEq for DynTag
deriving instance DecidableEq for DynEntry
deriving instance DecidableEq for Symbol
instance instDecidableEqStringTable_enroll : DecidableEq StringTable := inferInstance
deriving instance DecidableEq for SectionContent
deriving instance DecidableEq for Section
deriving instance DecidableEq for ElfFile

def certify (e : ElfFile) (v : ValidElfFile) : Option (PLift (NoopFields e v)) := do
  let .isTrue h := (inferInstance : Decidable (v.header = e.header)) | none
  let .isTrue p := (inferInstance : Decidable (v.phdrs = e.phdrs)) | none
  let .isTrue s := (inferInstance : Decidable (applyDynsym e v.dynsym = e)) | none
  let .isTrue d := (inferInstance : Decidable (applyDynamic e v.dynamic = e)) | none
  let .isTrue k := (inferInstance : Decidable (applyVersym e v.versym = e)) | none
  let .isTrue y := (inferInstance : Decidable (applySysvHash e v.sysvHash = e)) | none
  let .isTrue g := (inferInstance : Decidable (applyGnuHash e v.gnuHash = e)) | none
  let .isTrue n := (inferInstance : Decidable (applyVerneed e v.verneed = e)) | none
  let .isTrue i := (inferInstance : Decidable (applyInterp e v.interp = e)) | none
  return ⟨⟨h,p,s,d,k,y,g,n,i⟩⟩
end Patchelf.Research.FittingSlot
