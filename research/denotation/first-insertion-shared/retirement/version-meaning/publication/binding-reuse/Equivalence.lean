import Export
import Definition

open private VersionedExport.region VersionedExport.fetchMapped VersionedExport.withStrings from Export
open private ElfInput.region ElfInput.fetchMapped ElfInput.withStrings from ElfInput
open PackageBinding ElfInput Editor.Header

private theorem sameRegion (ps : Array Entry) (addr len : Nat) :
    VersionedExport.region ps addr len = ElfInput.region ps addr len := rfl

private theorem sameQuery (b : ByteArray) (ps : Array Entry) (q : Acquisition.Query α) :
    VersionedExport.fetchMapped b ps q = ElfInput.fetchMapped b ps q := by
  induction q with
  | done => rfl
  | bytes a k ih =>
    simp only [VersionedExport.fetchMapped, ElfInput.fetchMapped, sameRegion]
    cases ElfInput.region ps a.pos a.len <;> simp [ih,bind,Except.bind]

private theorem sameStrings (b : ByteArray)
    (k : Format → Array Entry → (Nat → Except String Nat) → ByteArray → Except String α) :
    VersionedExport.withStrings b k = ElfInput.withStrings b (fun f ps _ one pool => k f ps one pool) := by
  simp only [VersionedExport.withStrings, ElfInput.withStrings, sameRegion]

theorem sameExportReading (src symbol : ByteArray) :
    VersionedExport.observe src symbol = FirstPathDefinition.observe src symbol := by
  have read : @VersionedExport.fetchMapped (Except String (List (Nat × Nat))) src =
      @ElfInput.fetchMapped _ src := funext fun ps => funext (sameQuery src ps)
  unfold VersionedExport.observe FirstPathDefinition.observe
  rw [sameStrings]
  simp only [sameRegion,read]
  congr 1
