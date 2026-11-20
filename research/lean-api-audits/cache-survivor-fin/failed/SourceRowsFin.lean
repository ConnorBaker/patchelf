import ValidityTransfer
import FinTrial
open Patchelf.Elf ClassView StoredNeeded
namespace Patchelf.Elf.ResolutionCache.Phases
open OriginalComparison.ModeImage Patchelf.Research.ProductionInsertion
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
namespace SourceEq
deriving instance DecidableEq for Symbol, DynEntry, StringTable, SectionContent
end SourceEq
open SourceEq

def sourceDemand (p : Prop) [Decidable p] : Option (PLift p) :=
 if h : p then some ⟨h⟩ else none

theorem patch_kind : (patchSection src ws h).type=h.type := by
 unfold patchSection
 split
 · exact sectionFromShdr_type src h
 · exact decodeSectionContent_type _ _

theorem patch_name : (patchSection src ws h).name=h.name := by
 unfold patchSection
 split <;> rfl

theorem patch_content (valid : Licensed src ws []) (license : Licensed src ws [field h]) :
 (patchSection src ws h).content=decodeSectionContent src h := by
 have cover : h.type ≠ Layout.ShType.SHT_NOBITS →
  if ws.any (fun w => (field h).overlaps w.1) then h.offset.val+h.size.val≤src.size
  else Licensed src ws [field h] := by
  intro _
  split
  · exact (license.2 (field h) (by simp)).1
  · exact license
 have image := congrArg Section.content (section_image valid h cover)
 change decodeSectionContent (emit src ws) h = (patchSection src ws h).content at image
 rw [←image]
 exact decodeSectionContent_frame _ _ h h rfl rfl (fun _ => by
  simpa only [field,Span.bytes,Reader.readBytes] using (emit_read license (s:=field h) (by simp)))

attribute [local irreducible] patchSection decodeSectionContent

/-- Original typed contents are grounded by reading original bytes at the
planned copied descriptor. The only changed descriptor fields may be ones
that this actual content decoder does not consume. -/
def sourceRow (src : ByteArray) (ws : Words) (valid : Licensed src ws [])
 (old : Section) (h : SectionHeader) : Option (PLift (SectionOrigin old (patchSection src ws h))) := do
 let ⟨name,read⟩ ← sourceDemand (old.name=h.name ∧ old.content=decodeSectionContent src h)
 have kind : old.type=h.type := by
  change old.content.type=h.type
  rw [read]; exact decodeSectionContent_type src h
 if structural : h.type=Layout.ShType.SHT_STRTAB ∨ h.type=Layout.ShType.SHT_DYNAMIC ∨ h.type=Layout.ShType.SHT_DYNSYM then
  let ⟨license⟩ ← sourceDemand (Licensed src ws [field h])
  have content := (patch_content valid license).trans read.symm
  return ⟨⟨patch_name.trans name.symm,⟨(patch_kind.trans kind.symm),
   (fun _ eq => content.symm.trans eq),
   (fun _ eq => content.symm.trans eq),
   (fun rows eq => ⟨rows,content.symm.trans eq,rfl⟩)⟩⟩⟩
 else
  have strings : ∀ st, (patchSection src ws h).content=.strtab st → old.content=.strtab st := by
   intro st eq
   have k := patch_kind (src:=src) (ws:=ws) (h:=h)
   change (patchSection src ws h).content.type=h.type at k
   rw [eq] at k
   exact False.elim (structural (Or.inl k.symm))
  have dynamic : ∀ rows, (patchSection src ws h).content=.dynamic rows → old.content=.dynamic rows := by
   intro rows eq
   have k := patch_kind (src:=src) (ws:=ws) (h:=h)
   change (patchSection src ws h).content.type=h.type at k
   rw [eq] at k
   exact False.elim (structural (Or.inr (Or.inl k.symm)))
  have symbols : ∀ rows, (patchSection src ws h).content=.dynsym rows →
   ∃ prior,old.content=.dynsym prior ∧rows.map Symbol.st_name=prior.map Symbol.st_name := by
   intro rows eq
   have k := patch_kind (src:=src) (ws:=ws) (h:=h)
   change (patchSection src ws h).content.type=h.type at k
   rw [eq] at k
   exact False.elim (structural (Or.inr (Or.inr k.symm)))
  return ⟨⟨patch_name.trans name.symm,⟨patch_kind.trans kind.symm,strings,dynamic,symbols⟩⟩⟩
end Patchelf.Elf.ResolutionCache.Phases

namespace Patchelf.Elf.ResolutionCache.Phases
open OriginalComparison.ModeImage
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false

theorem ContentOrigin.stringsForward (r : ContentOrigin old fresh) (read : old=.strtab st) :
 fresh=.strtab st := by
 have kind : fresh.type=Layout.ShType.SHT_STRTAB := by rw [r.kind,read]; rfl
 have ex : ∃ s, fresh=.strtab s := by
  cases fresh with
  | raw ty allowed bytes =>
   change ty=Layout.ShType.SHT_STRTAB at kind
   subst ty
   have : Layout.ShType.SHT_STRTAB.isStructural=true := by decide
   rw [this] at allowed
   contradiction
  | strtab t => exact ⟨t,rfl⟩
  | dynamic | dynsym | versym | nobits =>
   simp [SectionContent.type,Layout.ShType.SHT_STRTAB,Layout.ShType.SHT_DYNAMIC,
    Layout.ShType.SHT_DYNSYM,Layout.ShType.SHT_GNU_VERSYM,Layout.ShType.SHT_NOBITS] at kind
 obtain ⟨s,hs⟩ := ex
 have same := SectionContent.strtab.inj ((r.strings s hs).symm.trans read)
 exact hs.trans (congrArg SectionContent.strtab same)

def allSource (n : Nat) (p : Fin n → Prop)
 (f : (i : Fin n) → Option (PLift (p i))) : Option (PLift (∀ i, p i)) :=
 match n with
 | 0 => some ⟨fun i => Fin.elim0 i⟩
 | k+1 => do
  let ⟨first⟩ ← f 0
  let ⟨rest⟩ ← allSource k (fun i => p i.succ) (fun i => f i.succ)
  return ⟨fun i => Fin.cases first rest i⟩

def sourceSurvivors (src : ByteArray) (ws : Words) (valid : Licensed src ws [])
 (old : ElfFile) (oldValid : old.IsValid) (removed : Nat) (h : ElfHeader) :
 Option (SurvivingSections old (typedModel src ws h)) := do
 let ⟨shape⟩ ← sourceDemand (removed<old.sections.size ∧ 0<removed ∧
  h.shnum.toNat=old.sections.size-1 ∧ h.shstrndx.toNat<h.shnum.toNat ∧
  CacheRoles.originalIndex removed h.shstrndx.toNat=old.header.shstrndx.toNat)
 let original (j : Fin h.shnum.toNat) : Fin old.sections.size :=
  Fin.cast (by omega : old.sections.size-1+1=old.sections.size)
   (FinTrial.succAbove ⟨removed,by omega⟩ ⟨j.val,by rw [←shape.2.2.1];exact j.isLt⟩)
 have original_eq (j : Fin h.shnum.toNat) :
  (original j).val=CacheRoles.originalIndex removed j.val := FinTrial.value _ _
 let ⟨rows⟩ ← allSource h.shnum.toNat
  (fun j => SectionOrigin old.sections[original j]
   (patchSection src ws ((sectionImage src ws h)[j.val]' (by simpa [sectionImage] using j.isLt))))
  (fun j => sourceRow src ws valid old.sections[original j] ((sectionImage src ws h)[j.val]' (by simpa [sectionImage] using j.isLt)))
 let fresh := typedModel src ws h
 have size : fresh.sections.size=h.shnum.toNat := by simp [fresh,typedModel,sectionImage]
 let origin (j : Fin fresh.sections.size) : Fin old.sections.size := original ⟨j.val,by rw [←size];exact j.isLt⟩
 have row (j : Fin fresh.sections.size) : SectionOrigin old.sections[origin j] fresh.sections[j] := by
  change SectionOrigin old.sections[origin j] (((sectionImage src ws h).map (patchSection src ws))[j.val]' (by simpa only [fresh,typedModel] using j.isLt))
  rw [Array.getElem_map]
  exact rows ⟨j.val,by rw [←size];exact j.isLt⟩
 have injective : Function.Injective origin := by
  intro a b same
  apply Fin.ext
  exact CacheRoles.original_injective removed (by simpa only [origin,original_eq] using congrArg Fin.val same)
 have zero : ∀ nonempty : 0<fresh.sections.size, (origin ⟨0,nonempty⟩).val=0 := by
  intro _;simpa only [origin,original_eq] using CacheRoles.original_zero shape.2.1
 have oldBound := oldValid.header_counts.2.2.2.2
 match table : old.shstrtab with
 | none => none
 | some st => do
  have oldContent : old.sections[old.header.shstrndx.toNat].content=SectionContent.strtab st := by
   unfold ElfFile.shstrtab at table
   rw [dif_pos oldBound] at table
   cases hc : old.sections[old.header.shstrndx.toNat].content with
   | strtab t =>
    simp only [hc,Option.some.injEq] at table
    exact congrArg SectionContent.strtab table
   | _ => simp only [hc] at table
  have newBound : fresh.header.shstrndx.toNat<fresh.sections.size := by
   change h.shstrndx.toNat<fresh.sections.size
   rw [size];exact shape.2.2.2.1
  have route : (origin ⟨fresh.header.shstrndx.toNat,newBound⟩).val=old.header.shstrndx.toNat := by simpa only [origin,original_eq] using shape.2.2.2.2
  have content : fresh.sections[fresh.header.shstrndx.toNat].content=SectionContent.strtab st := by
   apply (row ⟨fresh.header.shstrndx.toNat,newBound⟩).payload.stringsForward
   simpa only [route] using oldContent
  have names : fresh.shstrtab=old.shstrtab := by
   rw [table]
   simp only [ElfFile.shstrtab,dif_pos newBound,content]
  return ⟨origin,injective,zero,row,names⟩
end Patchelf.Elf.ResolutionCache.Phases
