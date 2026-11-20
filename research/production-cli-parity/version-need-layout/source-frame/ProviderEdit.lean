import ProviderFrame
namespace Patchelf.Research.NeedStable
open Elf Elf.Reader Elf.Writer

theorem rewrite_first (v : Verneed) (rest : Array Verneed) (ds : StringSection) (old : String) (newFile : UInt32)
    (inside : v.vn_file.toNat < ds.size) (hit : ds.lookup ⟨_,inside⟩ = some old.toUTF8)
    (others : ∀ a ∈ rest, ∀ h : a.vn_file.toNat < ds.size, ds.lookup ⟨_,h⟩ ≠ some old.toUTF8) :
    (VerneedSection.mk (#[v] ++ rest)).rewriteVnFile ds old newFile =
      ⟨#[{v with vn_file := newFile}] ++ rest⟩ := by
  unfold VerneedSection.rewriteVnFile
  simp only [Array.map_append,show #[v] = #[].push v from rfl,Array.map_push,Array.map_empty,inside,dif_pos,hit,if_true]
  congr 2
  apply Array.ext
  · simp
  · intro i h k
    simp only [Array.getElem_map]
    split
    · rename_i good
      split
      · rename_i value eq
        split
        · rename_i equal
          exact False.elim (others _ (Array.getElem_mem k) good (eq.trans (congrArg some equal)))
        · rfl
      · rfl
    · rfl

theorem rewrite_provider_bytes (src : ByteArray) (ds : StringSection) (old : String) (newFile : UInt32)
    (fuel : Nat) (rest : Array Verneed)
    (fit : Bounded src (Decode.decodeVerneedChain src 0 fuel))
    (rows : Decode.decodeVerneedChain src 0 fuel = #[Decode.decodeVerneed src 0] ++ rest)
    (inside : (Decode.decodeVerneed src 0).vn_file.toNat < ds.size)
    (hit : ds.lookup ⟨_,inside⟩ = some old.toUTF8)
    (others : ∀ a ∈ rest, ∀ h : a.vn_file.toNat < ds.size, ds.lookup ⟨_,h⟩ ≠ some old.toUTF8)
    (laterAux : 8 ≤ (Decode.decodeVerneed src 0).vn_aux.toNat ∨ (Decode.decodeVerneed src 0).aux = #[])
    (laterHeaders : 8 ≤ (Decode.decodeVerneed src 0).vn_next.toNat ∨ rest = #[]) :
    Adapter.writeVerneedInto ((VerneedSection.mk (Decode.decodeVerneedChain src 0 fuel)).rewriteVnFile ds old newFile) src =
      providerBytes src newFile := by
  rw [rows,rewrite_first _ _ _ _ _ inside hit others]
  exact first_provider _ _ _ _ fit rows laterAux laterHeaders

theorem provider_readback (src : ByteArray) (newFile : UInt32) (fit : 8 ≤ src.size) :
    (Decode.decodeVerneed (providerBytes src newFile) 0).vn_file = newFile := by
  change readU32 (src.extract 0 4 ++ writeU32 newFile ++ src.extract 8 src.size) 4 = newFile
  have four : (src.extract 0 4).size = 4 := by simp [ByteArray.size_extract]; omega
  rw [readU32_append_left _ _ _ (by simp [ByteArray.size_append,four])]
  simpa [four,readU32_writeU32] using readU32_append_right (src.extract 0 4) (writeU32 newFile) 0 (by simp)
end Patchelf.Research.NeedStable
#print axioms Patchelf.Research.NeedStable.rewrite_provider_bytes
#print axioms Patchelf.Research.NeedStable.provider_readback
