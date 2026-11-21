import Package
import Patchelf.Elf.SectionOps
import NativeHeaderFrame
import SectionFrame
import DecodedFrame
import Patchelf.Elf.SourceInsertion.AssignedSlice
open Patchelf Patchelf.Elf ClassView StoredNeeded
namespace PackageRpath.Wire

abbrev area (s : SectionHeader) : Span := ⟨s.offset.val,s.size.val⟩

def localContent (src : ByteArray) (ws : Words) (s : SectionHeader)
    (ok : (area s).pos + (area s).len ≤ src.size) :=
  decodeSectionContent (ModeVersions.assignedWindow src ws (area s) ok) {s with offset := ⟨0⟩}

theorem local_eq (src : ByteArray) (ws : Words) (s : SectionHeader) (ok : (area s).pos+(area s).len ≤ src.size) :
    decodeSectionContent (emit src ws) s = localContent src ws s ok := by
  unfold localContent
  refine Research.ProductionInsertion.decodeSectionContent_frame (emit src ws) _ s {s with offset := ⟨0⟩} rfl rfl ?_
  intro _
  have eq := ModeVersions.window_eq src ws (area s) ok
  change (area s).bytes (emit src ws) = _
  rw [eq]
  let b := ModeVersions.assignedWindow src ws (area s) ok
  have sz : b.size = s.size.val := Array.size_ofFn
  change b = b.extract 0 (0 + s.size.val)
  rw [Nat.zero_add,←sz,ByteArray.extract_zero_size]

abbrev raw (src : ByteArray) (h : ElfHeader) := Decode.decodeShdrs src h.shoff.val h.shnum.toNat
abbrev image (src : ByteArray) (h : ElfHeader) :=
  ElfFile.mk h (Decode.decodePhdrs src h.phoff.val h.phnum.toNat) (sectionsFromShdrs src (raw src h))

def frozen (src : ByteArray) (_ws : Words) (h : ElfHeader) (di : Nat) : List Span :=
  [⟨0,64⟩] ++ (List.range h.phnum.toNat).map (fun i => ⟨h.phoff.val+i*56,56⟩) ++
  (List.range h.shnum.toNat).map (fun i => ⟨h.shoff.val+i*64,64⟩) ++
  ((raw src h).toList.zipIdx.filterMap fun (s,i) =>
    if i != di && s.type != Layout.ShType.SHT_NOBITS && s.size.val != 0 then some (area s) else none)

theorem tables {src ws h di} (license : Licensed src ws (frozen src ws h di)) :
    Parse.parseHeader (emit src ws) = Parse.parseHeader src ∧
    raw (emit src ws) h = raw src h ∧
    Decode.decodePhdrs (emit src ws) h.phoff.val h.phnum.toNat =
      Decode.decodePhdrs src h.phoff.val h.phnum.toNat := by
  have same (s) (m : s ∈ frozen src ws h di) := emit_read license m
  refine ⟨Parse.header_frame emit_size (same ⟨0,64⟩ (by simp [frozen])), ?_, ?_⟩
  · apply sectionFrame
    intro j
    let s : Span := ⟨h.shoff.val+j.val*64,64⟩
    have m : s ∈ frozen src ws h di := by simp [frozen,s]; exact .inr (.inl ⟨_,j.isLt,rfl⟩)
    have fit := (license.2 s m).1
    exact ⟨by simpa [s] using fit,fit,same s m⟩
  · apply Array.ext (by simp)
    intro j hj _
    have n : j < h.phnum.toNat := by simpa using hj
    let s : Span := ⟨h.phoff.val+j*56,56⟩
    have m : s ∈ frozen src ws h di := by simp [frozen,s]; exact .inl ⟨_,n,rfl⟩
    have fit := (license.2 s m).1
    rw [Decode.decodePhdrs_getElem,Decode.decodePhdrs_getElem,decodePhdr_eq_slice _ _ (by simpa [s] using fit),decodePhdr_eq_slice src _ fit]
    exact congrArg (fun b => Decode.decodePhdr b 0) (same s m)

private theorem sameElf {a b : ElfFile} (h : a.header=b.header) (p : a.phdrs=b.phdrs) (s : a.sections=b.sections) : a=b := by
  cases a; cases b; simp_all

set_option maxHeartbeats 1800000 in
theorem image_eq {src ws h di} (license : Licensed src ws (frozen src ws h di))
    (head : Parse.parseHeader src = .ok h) (bound : di < (raw src h).size)
    (fit : (area (raw src h)[di]).pos + (area (raw src h)[di]).len ≤ src.size) :
    parseImage (emit src ws) = .ok ((image src h).updateSectionContent di
      (localContent src ws (raw src h)[di] fit)) := by
  obtain ⟨hh,sh,ph⟩ := tables license
  unfold raw at sh
  simp only [parseImage,hh,head,Bind.bind,Except.bind,Pure.pure,Except.pure,ph,sh]
  congr 1
  apply sameElf
  · rw [ElfFile.updateSectionContent_header]
  · rw [ElfFile.updateSectionContent_phdrs]
  apply Array.ext (by simp [image,sectionsFromShdrs])
  intro j hj ht
  have sj : j < (raw src h).size := by simpa [sectionsFromShdrs] using hj
  have sb : j < (image src h).sections.size := by simpa [image,sectionsFromShdrs] using sj
  by_cases selected : j=di
  · subst j
    rw [ElfFile.updateSectionContent_getElem_self _ _ _ sb ht]
    simp only [sectionsFromShdrs,Array.getElem_map,sectionFromShdr]
    rw [local_eq src ws _ fit]
  · rw [ElfFile.updateSectionContent_getElem_ne _ _ _ _ sb selected ht]
    simp only [sectionsFromShdrs,Array.getElem_map,sectionFromShdr]
    congr 1
    apply Research.ProductionInsertion.decodeSectionContent_frame _ _ _ _ rfl rfl
    intro live
    by_cases empty : (raw src h)[j].size.val=0
    · simp [Reader.readBytes,empty]
    · apply emit_read license (s := area (raw src h)[j])
      unfold frozen
      simp only [List.mem_append]
      right
      apply List.mem_filterMap.mpr
      refine ⟨((raw src h)[j],j),?_,by simp [selected,live,empty]⟩
      rw [List.mk_mem_zipIdx_iff_getElem?]; simp
end PackageRpath.Wire
