import TagWindow
namespace Patchelf.Research.NativeExtents
open Patchelf.Elf ClassView StoredNeeded Research.Soname

def originalRows (src : ByteArray) (h : ElfHeader) :=
  Decode.decodeShdrs src h.shoff.val h.shnum.toNat

def fileWith (src : ByteArray) (h : ElfHeader) (sections : Array Elf.Section) : ElfFile :=
  ⟨h, Decode.decodePhdrs src h.phoff.val h.phnum.toNat, sections⟩

def reopened (src : ByteArray) (h : ElfHeader) :=
  fileWith src h (sectionsFromShdrs src (originalRows src h))

/-- Replace only the original decoded DYNAMIC length by its one-row extension.
    Both geometry predicates below remain the native validator's own definitions. -/
def extended (src : ByteArray) (sh : SectionHeader) : Elf.Section :=
  let old := sectionFromShdr src sh
  if sh.type = Layout.ShType.SHT_DYNAMIC then
    {old with content := .dynamic ((Decode.decodeDynamic src sh.offset.val (sh.size.val/16)).push ⟨.null,0⟩)}
  else old

theorem extended_kind (b : ByteArray) (sh : SectionHeader) : (extended b sh).type = sh.type := by
  unfold extended
  split
  · rename_i eq; exact eq.symm
  · exact sectionFromShdr_type _ _

theorem extended_off (b : ByteArray) (sh : SectionHeader) : (extended b sh).offset = sh.offset := by
  unfold extended; split <;> rfl

theorem extended_size (sh : SectionHeader) (hd : sh.type = Layout.ShType.SHT_DYNAMIC)
    (growth : (Decode.decodeDynamic dst sh.offset.val (sh.size.val/16)).size =
      (Decode.decodeDynamic src sh.offset.val (sh.size.val/16)).size + 1) :
    (sectionFromShdr dst sh).encodedSize = (extended src sh).encodedSize := by
  simp [extended,hd,sectionFromShdr,decodeSectionContent,Section.encodedSize,Layout.ShType.SHT_DYNAMIC,
    Layout.ShType.SHT_NOBITS,Layout.ShType.SHT_STRTAB,growth,Layout.dynEntrySize]

def Geometry (e : ElfFile) := e.sectionsNonOverlapping ∧ e.shdrSectionDisjoint
instance (e : ElfFile) : Decidable (Geometry e) := inferInstanceAs (Decidable (_ ∧ _))

theorem geometry_map (h : ElfHeader) (ss : Array SectionHeader)
    (sizes : ∀ s ∈ ss, (sectionFromShdr dst s).encodedSize = (extended src s).encodedSize)
    (model : Geometry (fileWith src h (ss.map (extended src)))) :
    Geometry (fileWith dst h (sectionsFromShdrs dst ss)) := by
  obtain ⟨apart,table⟩ := model
  simp only [fileWith,ElfFile.sectionsNonOverlapping,ElfFile.shdrSectionDisjoint,Array.size_map,
    Array.getElem_map,extended_kind,extended_off] at apart table
  constructor
  · intro i hi j hj neq
    have a : i < ss.size := by simpa [fileWith,sectionsFromShdrs] using hi
    have b : j < ss.size := by simpa [fileWith,sectionsFromShdrs] using hj
    simpa only [fileWith,sectionsFromShdrs,Array.getElem_map,sectionFromShdr_type,
      sizes _ (Array.getElem_mem a),sizes _ (Array.getElem_mem b)] using apart i a j b neq
  · intro i hi
    have a : i < ss.size := by simpa [fileWith,sectionsFromShdrs] using hi
    simpa only [fileWith,sectionsFromShdrs,Array.size_map,Array.getElem_map,sectionFromShdr_type,
      sizes _ (Array.getElem_mem a)] using table i a

end Patchelf.Research.NativeExtents
