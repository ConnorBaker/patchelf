import PlanOps
open Patchelf.Elf ClassView StoredNeeded Reader
namespace Patchelf.Elf.ResolutionCache.Phases

def Fits (ws : Words) (n : Nat) := ∀ w ∈ ws, w.1.pos+w.2.size ≤ n ∧ w.1.len=w.2.size

attribute [local irreducible] emit assigned in
theorem emit_prefix (full : ByteArray) (ws : Words) (n : Nat) (bound : n ≤ full.size) (fit : Fits ws n) :
    emit (full.extract 0 n) ws = (emit full ws).extract 0 n := by
  have sz : (full.extract 0 n).size = n := by simp [ByteArray.size_extract,bound]
  have fa : Fits ws full.size := fun w h => ⟨Nat.le_trans (fit w h).1 bound,(fit w h).2⟩
  have fb : Fits ws (full.extract 0 n).size := by rw [sz]; exact fit
  apply ByteArray.ext_getElem
  · simp [ByteArray.size_extract,bound]
  · intro i ha hb
    have inside : i<n := by simpa only [emit_size,sz] using ha
    have inFull : i<full.size := Nat.lt_of_lt_of_le inside bound
    have a := read_byte (full.extract 0 n) ws fb i
    have b := read_byte full ws fa i
    simp only [readByte,sz,inside,if_true,inFull] at a b
    simp only [readU8,dif_pos ha,dif_pos (show i<(emit full ws).size by simpa using inFull),
      dif_pos (show i<(full.extract 0 n).size by simpa [sz] using inside),dif_pos inFull,
      ByteArray.getElem_extract,Nat.zero_add] at a b ⊢
    exact a.trans b.symm

theorem emit_join (src : ByteArray) (x y : Words) :
    emit (emit src x) y = emit src (y++x) := by simp [emit,List.foldr_append]
end Patchelf.Elf.ResolutionCache.Phases
