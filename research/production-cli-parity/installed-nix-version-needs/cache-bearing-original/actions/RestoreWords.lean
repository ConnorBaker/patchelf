import PrefixWrites
import TrailerTransport
open Patchelf.Elf ClassView StoredNeeded Reader
namespace Patchelf.Elf.ResolutionCache.Phases

theorem suffix_unassigned (fit : Fits ws n) (pos : n ≤ i) : assigned ws i = none := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨s,b⟩ := w
    have endpos := (fit (s,b) (by simp)).1
    have none : b[i-s.pos]? = none := getElem?_neg _ _ (by dsimp only at endpos; omega)
    have rest := ih (fun r h => fit r (by simp [h]))
    simp [assigned,none] at rest ⊢
    exact rest

attribute [local irreducible] emit assigned in
theorem emit_suffix (full : ByteArray) (ws : Words) (n : Nat) (bound : n ≤ full.size) (fit : Fits ws n) :
    (emit full ws).extract n full.size = full.extract n full.size := by
  have fa : Fits ws full.size := fun w h => ⟨Nat.le_trans (fit w h).1 bound,(fit w h).2⟩
  apply ByteArray.ext_getElem
  · simp [ByteArray.size_extract]
  · intro i a b
    have hi : n+i<full.size := by simp only [ByteArray.size_extract,Nat.min_self] at b; omega
    have eq := read_byte full ws fa (n+i)
    simp only [readByte,hi,if_true,suffix_unassigned fit (Nat.le_add_right n i),Option.getD_none] at eq
    simpa only [readU8,dif_pos (show n+i<(emit full ws).size by simpa using hi),dif_pos hi,
      ByteArray.getElem_extract] using eq

theorem restore_emit (full : ByteArray) (ws : Words) (n : Nat) (bound : n ≤ full.size) (fit : Fits ws n) :
    let out := emit (full.extract 0 n) ws
    full.copySlice n out out.size (full.size-n) = emit full ws := by
  dsimp only
  rw [emit_prefix full ws n bound fit,ByteArray.copySlice_eq_append]
  have h : ((emit full ws).extract 0 n).size=n := by simp [ByteArray.size_extract,bound]
  simp only [h,Nat.add_sub_of_le bound]
  have tail := emit_suffix full ws n bound fit
  have eq := ByteArray.extract_eq_extract_append_extract (a:=emit full ws) (i:=0) (k:=full.size) n
    (by omega) bound
  simp only [← emit_size (src:=full) (ws:=ws),ByteArray.extract_zero_size] at eq
  have empty : (emit full ws).extract full.size n = ByteArray.empty := by
    apply ByteArray.ext_getElem
    · simp [ByteArray.size_extract,bound]
    · intro i _ hi; simp at hi
  simp [bound,tail,ByteArray.extract_extract,empty] at eq ⊢
  exact eq.symm
end Patchelf.Elf.ResolutionCache.Phases
