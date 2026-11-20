import SourceRows
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.CLI
namespace Patchelf.Elf.ResolutionCache.Phases
open OriginalComparison.ModeImage

def typedReadSource (src : ByteArray) (ws : Words) (valid : Licensed src ws [])
 (enough : 64 ≤ src.size) (old : ElfFile) (original : old.IsValid) (removed : Nat) :
 Option {pe : ParsedElf // parse (emit src ws) = .ok pe} := do
 let some ⟨h,rel⟩ := (projectedHeader src ws).attach | none
 let ⟨sizes⟩ ← sourceDemand (h.phentsize.toNat=Layout.phdrSize ∧
  h.shentsize.toNat=Layout.shdrSize ∧h.shstrndx.toNat<h.shnum.toNat)
 if dims : h.phoff.val+h.phnum.toNat*56 ≤ src.size ∧ h.shoff.val+h.shnum.toNat*64 ≤ src.size then
  if frames : ∀ sh ∈ sectionImage src ws h, sh.type ≠ Layout.ShType.SHT_NOBITS →
    if ws.any (fun w => (field sh).overlaps w.1)
    then sh.offset.val+sh.size.val ≤ src.size else Licensed src ws [field sh] then
   let survivors ← sourceSurvivors src ws valid old original removed h
   have counts : (typedModel src ws h).headerCountsConsistent := by
    simpa [ElfFile.headerCountsConsistent,typedModel,programImage,sectionImage] using sizes
   have hv := survivors.valid original counts
   have image := parse_image valid (projected_header valid enough rel) dims.1 dims.2 frames
   return ⟨⟨typedModel src ws h,hv⟩,by
    simp [parse,image,bind,Except.bind,hv,pure,Except.pure]⟩
 none
end Patchelf.Elf.ResolutionCache.Phases
