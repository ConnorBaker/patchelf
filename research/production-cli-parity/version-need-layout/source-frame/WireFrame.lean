import Patchelf.Elf.Adapter
namespace Patchelf.Research.NeedStable
open Elf Elf.Writer Elf.Reader

theorem header_bytes (b : ByteArray) (p : Nat) (fit : p+16 ≤ b.size) :
    (Decode.decodeVerneed b p).writeHeader = b.extract p (p+16) := by
  simp only [Verneed.writeHeader,Decode.decodeVerneed,Layout.VerneedField.byteOffset,Nat.add_zero]
  rw [writeU16_readU16_extract b p (by omega),writeU16_readU16_extract b (p+2) (by omega),
    writeU32_readU32_extract b (p+4) (by omega),writeU32_readU32_extract b (p+8) (by omega),
    writeU32_readU32_extract b (p+12) (by omega)]
  simp [Nat.add_assoc]


theorem copy_back (src : ByteArray) (pos : Nat) (w : ByteArray) (width : w.size = 16)
    (fit : pos+16 ≤ src.size) (same : w = src.extract pos (pos+16)) :
    w.copySlice 0 src pos 16 = src := by
  rw [ByteArray.copySlice_eq_append]
  simp only [show w.data.size = 16 from width,Nat.sub_zero,Nat.zero_add,Nat.min_self]
  rw [show w.extract 0 16 = w by rw [←width]; simp,same]
  simp [Nat.max_eq_right fit]

def Along (next : α → Nat) (atPos : Nat → α → Prop) : Nat → List α → Prop
  | _, [] => True
  | i, x::xs => atPos i x ∧ Along next atPos (i+next x) xs

abbrev AuxAt (b : ByteArray) := Along (fun (a : Vernaux) => a.vna_next.toNat)
  (fun i a => i+16 ≤ b.size ∧ a.write = b.extract i (i+16))

abbrev HeadersAt (b : ByteArray) := Along (fun (v : Verneed) => v.vn_next.toNat)
  (fun i v => i+16 ≤ b.size ∧ v.writeHeader = b.extract i (i+16) ∧ AuxAt b (i+v.vn_aux.toNat) v.aux.toList)

private def auxStep (a : Vernaux) (r : MProd Nat ByteArray) : Id (ForInStep (MProd Nat ByteArray)) :=
  pure (.yield ⟨r.fst+a.vna_next.toNat,a.write.copySlice 0 r.snd r.fst 16⟩)

private theorem aux_fixed (b : ByteArray) (xs : List Vernaux) (pos : Nat) (good : AuxAt b pos xs) :
    (forIn xs (MProd.mk pos b) auxStep).snd = b := by
  induction xs generalizing pos with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨⟨fit,agrees⟩,rest⟩ := good
    rw [List.forIn_cons]
    change (forIn xs (MProd.mk _ (a.write.copySlice 0 b pos 16)) auxStep).snd = b
    rw [copy_back b pos a.write (Vernaux.write_size _) fit agrees]
    exact ih _ rest

private def headerStep (v : Verneed) (r : MProd ByteArray Nat) : Id (ForInStep (MProd ByteArray Nat)) :=
  pure (.yield ⟨(forIn v.aux (MProd.mk (r.snd+v.vn_aux.toNat)
    (v.writeHeader.copySlice 0 r.fst r.snd 16)) auxStep).snd,r.snd+v.vn_next.toNat⟩)

private theorem header_fixed (b : ByteArray) (xs : List Verneed) (pos : Nat) (good : HeadersAt b pos xs) :
    (forIn xs (MProd.mk b pos) headerStep).fst = b := by
  induction xs generalizing pos with
  | nil => rfl
  | cons v xs ih =>
    obtain ⟨⟨fit,agrees,aux⟩,rest⟩ := good
    rw [List.forIn_cons]
    change (forIn xs (MProd.mk ((forIn v.aux _ auxStep).snd) _) headerStep).fst = b
    have width : v.writeHeader.size = 16 := by simp [Verneed.writeHeader,ByteArray.size_append]
    rw [copy_back b pos v.writeHeader width fit agrees,←Array.forIn_toList,aux_fixed _ _ _ aux]
    exact ih _ rest

theorem writeInto_fixed (s : VerneedSection) (src : ByteArray) (fits : HeadersAt src 0 s.entries.toList) :
    Adapter.writeVerneedInto s src = src := by
  change (forIn s.entries (MProd.mk src 0) headerStep).fst = src
  rw [←Array.forIn_toList]
  exact header_fixed _ _ _ fits

end Patchelf.Research.NeedStable
#print axioms Patchelf.Research.NeedStable.writeInto_fixed
