import ModeImage
import NeededWord
import Coverage
import Patchelf.Elf.FileTrailer
open Patchelf Elf ClassView StoredNeeded OriginalComparison.ModeImage
namespace NeededWord

def original (src : ByteArray) (h : ElfHeader) : ElfFile :=
  ⟨h, Decode.decodePhdrs src h.phoff.val h.phnum.toNat, sectionsFromShdrs src (rows src h)⟩

def kept (src : ByteArray) (ws : Words) (s : SectionHeader) : Prop :=
  s.type ≠ Layout.ShType.SHT_NOBITS → Licensed src ws [field s]

instance (src : ByteArray) (ws : Words) (s : SectionHeader) : Decidable (kept src ws s) := by
  unfold kept; infer_instance

private theorem patchFields (s : SectionHeader)
    (hit : (patchSection src ws s).content = c) :
    patchSection src ws s = {sectionFromShdr src s with content := c} := by
  unfold patchSection at hit ⊢
  split <;> rename_i test <;> first | rw [if_pos test] at hit; rw [←hit] | rw [if_neg test] at hit; rw [←hit]

theorem model_update (ok : Licensed src ws []) (areas : Resource src ws h) (inside : i < (rows src h).size)
    (other : ∀ j : Fin (rows src h).size, j.val ≠ i → kept src ws (rows src h)[j.val])
    (hit : (patchSection src ws (rows src h)[i]).content = c) :
    model src ws h = (original src h).updateSectionContent i c := by
  let e := original src h
  have hi : i<e.sections.size := by simpa only [e,original,sectionsFromShdrs,Array.size_map] using inside
  have eqSec : (model src ws h).sections = (e.updateSectionContent i c).sections := by
    apply Array.ext
    · simp [model,e,original,sectionsFromShdrs]
    · intro k hk hk'
      have hk0 : k<(rows src h).size := by simpa only [model,Array.size_map] using hk
      have old : k<e.sections.size := by simpa only [ElfFile.updateSectionContent_sections_size] using hk'
      by_cases eq : k=i
      · subst k
        rw [e.updateSectionContent_getElem_self _ _ hi hk']
        simpa only [model,e,original,sectionsFromShdrs,Array.getElem_map] using patchFields _ hit
      · rw [e.updateSectionContent_getElem_ne _ _ _ old eq hk']
        let s := (rows src h)[k]
        have keep := other ⟨k,hk0⟩ eq
        simp only [model,e,original,sectionsFromShdrs,Array.getElem_map]
        change patchSection src ws s = sectionFromShdr src s
        rw [←section_image ok s (areas _ (Array.getElem_mem hk0))]
        unfold sectionFromShdr
        congr 1
        exact Research.ProductionInsertion.decodeSectionContent_frame _ _ s s rfl rfl
          (fun nb => emit_read (keep nb) (s:=field s) (by simp [s]))
  change model src ws h = e.updateSectionContent i c
  cases t : e.updateSectionContent i c
  rw [t] at eqSec
  have header := e.updateSectionContent_header i c
  have ph := e.updateSectionContent_phdrs i c
  rw [t] at header ph
  simp only at eqSec header ph
  dsimp only [model] at eqSec ⊢
  congr <;> first | exact header.symm | exact ph.symm

theorem parse_typed (image : parseImage b=.ok e) (ok : e.IsValid) :
    parse b=.ok ⟨e,ok⟩ := by
  unfold parse
  rw [image]
  simp only [bind,Except.bind,dif_pos ok]
  rfl

theorem owner_eq {e t : ElfFile} (header : t.header=e.header)
    (ph : t.phdrs=e.phdrs) (tab : rows a e.header=rows b e.header) :
    FileTrailer.ownership a t = FileTrailer.ownership b e := by
  simp only [FileTrailer.ownership,header,ph,rows] at tab ⊢
  rw [tab]

theorem validate_typed {src : ByteArray} {e : ElfFile} {t : ElfFile} {tok : t.IsValid}
    (dest : parse b=.ok ⟨t,tok⟩) (header : t.header=e.header) (ph : t.phdrs=e.phdrs)
    (extent : b.size = src.size) (tab : rows b e.header=rows src e.header)
    (rights : declaredSectionSupport src e = .ok (true,true))
    (load : t.IsLoadable) (covered : t.sectionFileInSomePtLoad) :
    validateBytes b = .ok () := by
  have support : declaredSectionSupport b t = declaredSectionSupport src e := by
    simp only [declaredSectionSupport,header,ph,extent,rows] at tab ⊢
    rw [tab]
  have last := Research.ProductionInsertion.coverage_lookup t |>.mpr covered
  simp [validateBytes,dest,support,rights,bind,Except.bind,validateLayoutWithSupport,load.pt_interp_agrees,
    load.pt_dynamic_agrees,load.segment_congruent,last]
end NeededWord
