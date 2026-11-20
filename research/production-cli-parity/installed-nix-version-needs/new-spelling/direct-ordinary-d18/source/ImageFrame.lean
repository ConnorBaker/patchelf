import NativeHeaderFrame
import DecodedFrame
import RewriteEmit
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
namespace DirectParser

def pcell (h : ElfHeader) (i : Nat) : Span := ⟨h.phoff.val + i*Layout.phdrSize,56⟩
def scell (h : ElfHeader) (i : Nat) : Span := ⟨h.shoff.val + i*Layout.shdrSize,64⟩
def field (s : SectionHeader) : Span := ⟨s.offset.val,s.size.val⟩
abbrev rows (src : ByteArray) (h : ElfHeader) := Decode.decodeShdrs src h.shoff.val h.shnum.toNat

structure Frames (src : ByteArray) (ws : Words) (h : ElfHeader) (i : Nat) : Prop where
  header : Licensed src ws [⟨0,64⟩]
  programs : ∀ k : Fin h.phnum.toNat, Licensed src ws [pcell h k]
  table : ∀ k : Fin h.shnum.toNat, Licensed src ws [scell h k]
  sections : ∀ k : Fin (rows src h).size, k.val ≠ i → (rows src h)[k].type ≠ Layout.ShType.SHT_NOBITS →
    Licensed src ws [field (rows src h)[k]]

def frames? (src : ByteArray) (ws : Words) (h : ElfHeader) (i : Nat) : Option (PLift (Frames src ws h i)) :=
  if f : Licensed src ws [Span.mk 0 64] ∧
      (∀ k : Fin h.phnum.toNat, Licensed src ws [pcell h k]) ∧
      (∀ k : Fin h.shnum.toNat, Licensed src ws [scell h k]) ∧
      (∀ k : Fin (rows src h).size, k.val ≠ i → (rows src h)[k].type ≠ Layout.ShType.SHT_NOBITS →
        Licensed src ws [field (rows src h)[k]]) then some ⟨⟨f.1,f.2.1,f.2.2.1,f.2.2.2⟩⟩ else none

theorem Frames.tables (f : Frames src ws h i) :
    Parse.parseHeader (emit src ws) = Parse.parseHeader src ∧
    Decode.decodePhdrs (emit src ws) h.phoff.val h.phnum.toNat =
      Decode.decodePhdrs src h.phoff.val h.phnum.toNat ∧
    rows (emit src ws) h = rows src h := by
  have hb := emit_read f.header (s:=Span.mk 0 64) (by simp)
  refine ⟨Parse.header_frame emit_size hb,?_,?_⟩
  · apply Array.ext
    · simp
    · intro k hk _
      have fit : k < h.phnum.toNat := by simpa using hk
      have lic := f.programs ⟨k,fit⟩
      have bound := (lic.2 (pcell h k) (by simp)).1
      have bytes := emit_read lic (s:=pcell h k) (by simp)
      rw [Decode.decodePhdrs_getElem,Decode.decodePhdrs_getElem,
        decodePhdr_eq_slice _ _ (by simpa [pcell] using bound),decodePhdr_eq_slice src (h.phoff.val+k*56) (by exact bound)]
      exact congrArg (fun b => Decode.decodePhdr b 0) bytes
  · apply Array.ext
    · simp [rows]
    · intro k hk _
      have fit : k < h.shnum.toNat := by simpa [rows] using hk
      have lic := f.table ⟨k,fit⟩
      have bound := (lic.2 (scell h k) (by simp)).1
      have bytes := emit_read lic (s:=scell h k) (by simp)
      simp only [rows,Decode.decodeShdrs_getElem]
      rw [decodeShdr_eq_slice _ _ (by simpa [scell] using bound),decodeShdr_eq_slice src (h.shoff.val+k*64) (by exact bound)]
      exact congrArg (fun b => Decode.decodeShdr b 0) bytes

def base (src : ByteArray) (h : ElfHeader) : ElfFile :=
  ⟨h,Decode.decodePhdrs src h.phoff.val h.phnum.toNat,sectionsFromShdrs src (rows src h)⟩

theorem Frames.contents (f : Frames src ws h i) (inside : i < (rows src h).size)
    (kind : ((rows src h)[i]'inside).type = Layout.ShType.SHT_STRTAB)
    (pool : (field ((rows src h)[i]'inside)).bytes (emit src ws) = p.bytes) :
    sectionsFromShdrs (emit src ws) (rows src h) =
      ((base src h).updateSectionContent i (.strtab p)).sections := by
  apply Array.ext
  · simp [sectionsFromShdrs,base]
  · intro k ha hb
    have hk : k < (rows src h).size := by simpa [sectionsFromShdrs] using ha
    have he : k < (sectionsFromShdrs src (rows src h)).size := by simpa [sectionsFromShdrs] using hk
    by_cases eq : k=i
    · subst eq
      rw [ElfFile.updateSectionContent_getElem_self (base src h) k _ he hb]
      simp only [base,sectionsFromShdrs,Array.getElem_map,sectionFromShdr]
      congr 1
      have non : (rows src h)[k].type ≠ Layout.ShType.SHT_NOBITS := kind ▸ (by decide : Layout.ShType.SHT_STRTAB ≠ Layout.ShType.SHT_NOBITS)
      simp only [decodeSectionContent,dif_neg non,dif_pos kind,Decode.decodeStringTable,SectionContent.strtab.injEq]
      apply congrArg StringTable.mk
      exact pool
    · rw [ElfFile.updateSectionContent_getElem_ne (base src h) i _ k he eq hb]
      simp only [base,sectionsFromShdrs,Array.getElem_map,sectionFromShdr]
      congr 1
      apply Patchelf.Research.ProductionInsertion.decodeSectionContent_frame _ _ _ _ rfl rfl
      intro nb
      exact emit_read (s:=field ((rows src h)[k])) (f.sections ⟨k,hk⟩ eq nb) (by simp)

private theorem file_ext {x y : ElfFile} (hh : x.header = y.header) (ph : x.phdrs = y.phdrs)
    (s : x.sections = y.sections) : x = y := by cases x; cases y; simp_all

theorem Frames.image (f : Frames src ws h i) (hh : Parse.parseHeader src = .ok h)
    (inside : i < (rows src h).size)
    (kind : ((rows src h)[i]'inside).type = Layout.ShType.SHT_STRTAB)
    (pool : (field ((rows src h)[i]'inside)).bytes (emit src ws) = p.bytes) :
    parseImage (emit src ws) = .ok ((base src h).updateSectionContent i (.strtab p)) := by
  obtain ⟨hd,ph,sh⟩ := f.tables
  unfold parseImage
  rw [hd,hh]
  change Except.ok (ε:=ParseError) (ElfFile.mk h _ (sectionsFromShdrs (emit src ws) (rows (emit src ws) h))) = _
  rw [sh,ph]
  apply congrArg Except.ok
  exact file_ext ((base src h).updateSectionContent_header i (.strtab p)).symm
    ((base src h).updateSectionContent_phdrs i (.strtab p)).symm (f.contents inside kind pool)
end DirectParser
#print axioms DirectParser.Frames.image
