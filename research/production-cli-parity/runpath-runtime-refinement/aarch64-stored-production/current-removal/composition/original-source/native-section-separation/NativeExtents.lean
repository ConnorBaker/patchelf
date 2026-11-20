import StoredPathRole
import NativeHeaderFrame
import Patchelf.Elf.Validate
namespace Patchelf.Research.NativeExtents
open Patchelf.Elf ClassView StoredNeeded Research.Soname

/-- The native decoder includes the first DT_NULL in its encoded size. -/
theorem decoded_count (b : ByteArray) (base limit start count : Nat) (acc : Array DynEntry)
    (fit : start+count < limit)
    (live : ∀ k < count, (Decode.decodeDynEntry b (base+(start+k)*16)).tag ≠ .null)
    (stop : (Decode.decodeDynEntry b (base+(start+count)*16)).tag = .null) :
    (Decode.decodeDynamicLoop b base limit start acc).size = acc.size+count+1 := by
  induction count generalizing start acc with
  | zero =>
    simp only [Nat.add_zero] at fit stop ⊢
    rw [Decode.decodeDynamicLoop]; simp [Layout.dynEntrySize,stop,Nat.not_le_of_lt fit]
  | succ n ih =>
    have h := live 0 (Nat.zero_lt_succ _)
    simp only [Nat.add_zero] at h
    rw [Decode.decodeDynamicLoop]
    simp only [show ¬start ≥ limit by omega, ↓reduceDIte,Layout.dynEntrySize]
    have tailCount := ih (start+1) (acc.push (Decode.decodeDynEntry b (base+start*16))) (by omega)
      (fun k hk => by
        have eq : start + 1 + k = start + (k+1) := by omega
        rw [eq]; exact live (k+1) (by omega))
      (by simpa [Nat.add_assoc,Nat.add_comm 1] using stop)
    rw [tailCount,Array.size_push]; omega

/-- Structural tables with fixed entry counts and raw sections retain encoded length under equal file size. -/
theorem unaffected (s : SectionHeader) (nonDyn : s.type ≠ Layout.ShType.SHT_DYNAMIC) (sizes : dst.size = src.size) :
    (sectionFromShdr dst s).encodedSize = (sectionFromShdr src s).encodedSize := by
  simp only [sectionFromShdr,decodeSectionContent]
  by_cases a : s.type = Layout.ShType.SHT_NOBITS
  · simp only [dif_pos a]
  simp only [dif_neg a]
  by_cases b : s.type = Layout.ShType.SHT_STRTAB
  · simp only [dif_pos b,Section.encodedSize,Decode.decodeStringTable,
      Reader.readBytes,ByteArray.size_extract,sizes]
  simp only [dif_neg b,dif_neg nonDyn]
  by_cases c : s.type = Layout.ShType.SHT_DYNSYM
  · simp only [dif_pos c,Section.encodedSize,Decode.decodeDynsym_size]
  simp only [dif_neg c]
  by_cases e : s.type = Layout.ShType.SHT_GNU_VERSYM
  · simp only [dif_pos e,Section.encodedSize,Decode.decodeVersym_size]
  simp only [dif_neg e,Section.encodedSize,Reader.readBytes,ByteArray.size_extract,sizes]

def headerSpans (h : ElfHeader) := (List.range h.shnum.toNat).map fun i =>
  (⟨h.shoff.val+i*64,64⟩ : Span)

theorem sameShdrs (h : ElfHeader) (lic : Licensed src ws (headerSpans h)) :
    Decode.decodeShdrs (emit src ws) h.shoff.val h.shnum.toNat =
    Decode.decodeShdrs src h.shoff.val h.shnum.toNat := by
  apply Array.ext
  · simp [Decode.decodeShdrs_size]
  · intro i l r
    have mem : (⟨h.shoff.val+i*64,64⟩ : Span) ∈ headerSpans h :=
      List.mem_map.mpr ⟨i,List.mem_range.mpr (by simpa [Decode.decodeShdrs_size] using r),rfl⟩
    have fit := (lic.2 _ mem).1
    rw [Decode.decodeShdrs_getElem,Decode.decodeShdrs_getElem]
    let off := h.shoff.val+i*64
    have inside : off+64 ≤ src.size := fit
    have outFit : off+64 ≤ (emit src ws).size := by simpa only [emit_size] using inside
    exact (decodeShdr_eq_slice (emit src ws) off outFit).trans
      ((congrArg (fun b => Decode.decodeShdr b 0) (emit_read lic mem)).trans
        (decodeShdr_eq_slice src off inside).symm)
end Patchelf.Research.NativeExtents
