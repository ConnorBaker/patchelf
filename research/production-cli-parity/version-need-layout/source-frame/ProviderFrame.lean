import SourceIdentity
import Patchelf.Elf.Ops.ReplaceNeeded
namespace Patchelf.Research.NeedStable
open Elf Elf.Reader Elf.Writer

abbrev providerBytes (src : ByteArray) (newFile : UInt32) :=
  src.extract 0 4 ++ writeU32 newFile ++ src.extract 8 src.size

private theorem patch_size (b : ByteArray) (f : UInt32) (fit : 16 ≤ b.size) :
    (providerBytes b f).size = b.size := by simp [providerBytes,ByteArray.size_append,ByteArray.size_extract]; omega

private theorem suffix (b : ByteArray) (f : UInt32) (fit : 16 ≤ b.size) (i : Nat) (later : 8 ≤ i) (inside : i+16 ≤ b.size) :
    (providerBytes b f).extract i (i+16) = b.extract i (i+16) := by
  have lim : min 4 b.size = 4 := by omega
  have width : (b.extract 0 4 ++ writeU32 f).size = 8 := by simp [ByteArray.size_append,ByteArray.size_extract,lim]
  calc
    _ = (b.extract 8 b.size).extract (i-8) (i+16-8) := by
      have m := ByteArray.extract_append_size_add' (a:=b.extract 0 4 ++ writeU32 f) (b:=b.extract 8 b.size)
        (i:=i-8) (j:=i+16-8) width.symm
      simpa only [show 8+(i-8) = i by omega,show 8+(i+16-8) = i+16 by omega] using m
    _ = _ := by rw [ByteArray.extract_extract]; congr 1 <;> omega


private theorem aux_after (src : ByteArray) (f : UInt32) (fit : 16 ≤ src.size)
    (xs : List Vernaux) (i : Nat) (later : 8 ≤ i) (h : AuxAt src i xs) :
    AuxAt (providerBytes src f) i xs := by
  induction xs generalizing i with
  | nil => trivial
  | cons a xs ih => exact ⟨⟨(patch_size _ _ fit).symm ▸ h.1.1, h.1.2.trans (suffix _ _ fit _ later h.1.1).symm⟩,
      ih _ (by omega) h.2⟩

private theorem headers_after (src : ByteArray) (f : UInt32) (fit : 16 ≤ src.size)
    (xs : List Verneed) (i : Nat) (later : 8 ≤ i) (h : HeadersAt src i xs) :
    HeadersAt (providerBytes src f) i xs := by
  induction xs generalizing i with
  | nil => trivial
  | cons v xs ih => exact ⟨⟨(patch_size _ _ fit).symm ▸ h.1.1,
      h.1.2.1.trans (suffix _ _ fit _ later h.1.1).symm,aux_after _ _ fit _ _ (by omega) h.1.2.2⟩,
      ih _ (by omega) h.2⟩

private theorem first_copy (v : Verneed) (rest : Array Verneed) (b c : ByteArray)
    (h : v.writeHeader.copySlice 0 b 0 16 = v.writeHeader.copySlice 0 c 0 16) :
    Adapter.writeVerneedInto ⟨#[v] ++ rest⟩ b = Adapter.writeVerneedInto ⟨#[v] ++ rest⟩ c := by
  unfold Adapter.writeVerneedInto
  simp only [←Array.forIn_toList,Array.toList_append,List.singleton_append,List.forIn_cons]
  rw [h]

private theorem copy_prefix (b w : ByteArray) (size : w.size = 16) :
    w.copySlice 0 b 0 16 = w ++ b.extract 16 b.size := by
  rw [ByteArray.copySlice_eq_append]
  simp only [show w.data.size = 16 from size,Nat.sub_zero,Nat.min_self,Nat.zero_add]
  rw [show w.extract 0 16 = w by rw [←size]; simp]
  simp

private theorem provider_copy (b : ByteArray) (v : Verneed) (f : UInt32)
    (decoded : v = Decode.decodeVerneed b 0) (fit : 16 ≤ b.size) :
    ({v with vn_file := f}).writeHeader.copySlice 0 b 0 16 = providerBytes b f := by
  subst v
  rw [copy_prefix _ _ (by simp [Verneed.writeHeader,ByteArray.size_append])]
  simp only [providerBytes,Verneed.writeHeader,Decode.decodeVerneed,Layout.VerneedField.byteOffset,Nat.zero_add]
  rw [writeU16_readU16_extract b 0 (by omega),writeU16_readU16_extract b 2 (by omega),
      writeU32_readU32_extract b 8 (by omega),writeU32_readU32_extract b 12 (by omega)]
  simp [ByteArray.append_assoc, Nat.max_eq_right fit]

theorem first_provider (src : ByteArray) (newFile : UInt32) (fuel : Nat) (rest : Array Verneed)
    (fit : Bounded src (Decode.decodeVerneedChain src 0 fuel))
    (rows : Decode.decodeVerneedChain src 0 fuel = #[Decode.decodeVerneed src 0] ++ rest)
    (laterAux : 8 ≤ (Decode.decodeVerneed src 0).vn_aux.toNat ∨ (Decode.decodeVerneed src 0).aux = #[])
    (laterHeaders : 8 ≤ (Decode.decodeVerneed src 0).vn_next.toNat ∨ rest = #[]) :
    Adapter.writeVerneedInto ⟨#[{Decode.decodeVerneed src 0 with vn_file := newFile}] ++ rest⟩ src =
      providerBytes src newFile := by
  let v := Decode.decodeVerneed src 0
  let z := {v with vn_file := newFile}
  let dst := providerBytes src newFile
  have orig := decoded_windows src fuel fit
  rw [rows] at orig
  simp only [Array.toList_append,List.singleton_append] at orig
  change HeadersAt src 0 (v::rest.toList) at orig
  obtain ⟨⟨enough,_,aux⟩,hdr⟩ := orig
  have copied : z.writeHeader.copySlice 0 src 0 16 = dst := provider_copy _ _ _ rfl enough
  have width : z.writeHeader.size = 16 := by simp [Verneed.writeHeader,ByteArray.size_append]
  have window : z.writeHeader = dst.extract 0 (0+16) := by
    rw [←copied,copy_prefix _ _ width]
    exact (ByteArray.extract_append_eq_left width.symm).symm
  have room : 16 ≤ dst.size := (patch_size _ _ enough).symm ▸ enough
  have fixed := copy_back dst 0 z.writeHeader width room window
  refine (first_copy z rest src dst (copied.trans fixed.symm)).trans (writeInto_fixed _ _ ?_)
  simp only [Array.toList_append,List.singleton_append]
  change HeadersAt dst 0 (z::rest.toList)
  refine ⟨⟨room,window,?_⟩,?_⟩
  · cases laterAux with
    | inl later => exact aux_after _ _ enough _ _ (by simpa [z,v] using later) aux
    | inr empty => change AuxAt dst _ v.aux.toList; change v.aux = #[] at empty; rw [empty]; trivial
  · cases laterHeaders with
    | inl later => exact headers_after _ _ enough _ _ (by simpa [z,v] using later) hdr
    | inr empty => subst rest; trivial

end Patchelf.Research.NeedStable
#print axioms Patchelf.Research.NeedStable.first_provider
