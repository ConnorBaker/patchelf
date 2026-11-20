import HoleGrowth
open Patchelf.Elf Patchelf.Elf.ClassView StoredNeeded
namespace Patchelf.Research.TrailerFrame
deriving instance DecidableEq for FileTrailer.Interval

def OneReady (src : ByteArray) (original : ElfFile) (ws : Words) : Prop :=
  let input := FileTrailer.split src original
  input.body = src ∧ (FileTrailer.ownership src original).stop ≤ src.size ∧
  ∃ r ∈ (input.holes.filter (FileTrailer.hasData src)).toList,
    input.holes.filter (FileTrailer.hasData src) = #[r] ∧ r.start < r.stop ∧ r.stop ≤ src.size ∧
    (FileTrailer.ownership src original).ranges.any
      (fun span => r.start < span.stop && span.start < r.stop) = false ∧
    ∃ p ∈ List.range' r.start (r.stop-r.start),
      src[p]! ≠ 0 ∧ Licensed src ws [⟨p,1⟩]

instance : Decidable (OneReady src original ws) := by unfold OneReady; infer_instance

def oneResource (src : ByteArray) (original : ElfFile) (ws : Words) :
    Except String (PLift (OneReady src original ws)) :=
  if h : OneReady src original ws then .ok ⟨h⟩
  else .error "original nonzero trailer hole has no retained-byte witness"

theorem one_restore (ready : OneReady src original ws)
    (parsed : parse (emit src ws) = .ok target)
    (ownership : FileTrailer.ownership (emit src ws) target.elf = FileTrailer.ownership src original) :
    ∃ restored, FileTrailer.restore src original (FileTrailer.split src original)
      (emit src ws) = .ok restored ∧
      (restored = emit src ws ∨ restored.size > (emit src ws).size) := by
  obtain ⟨body,bounded,r,_,holes,ordered,fit,free,p,hp,nonzero,licensed⟩ := ready
  have range : r.start ≤ p ∧ p < r.stop := by
    simp only [List.mem_range'] at hp
    obtain ⟨i,hi,rfl⟩ := hp
    constructor <;> omega
  have byteFit : p+1 ≤ src.size := (licensed.2 ⟨p,1⟩ (by simp)).1
  have read := emit_read licensed (s := ⟨p,1⟩) (by simp)
  have points := (ByteArray.extract_eq_extract_iff_getElem
    (by simpa only [emit_size] using byteFit) byteFit).mp read
  have point := points 0 (by decide)
  have nonzero' : (emit src ws)[p]! ≠ 0 := by
    have hs : p < src.size := by omega
    have ht : p < (emit src ws).size := by simpa only [emit_size] using hs
    rw [getElem!_pos src p hs] at nonzero
    rw [getElem!_pos (emit src ws) p ht]
    have eq : (emit src ws)[p] = src[p] := by simpa only [Nat.add_zero] using point
    simpa only [eq] using nonzero
  have inhabited : FileTrailer.hasData (emit src ws) r = true :=
    hasData_iff.mpr ⟨p,range.1,range.2,nonzero'⟩
  have law := restore_one (original := original) body parsed (by simpa only [ownership,emit_size] using bounded)
    holes (by simpa only [ownership] using free) (by omega) (by simpa only [emit_size] using fit) inhabited
  refine ⟨_,law,?_⟩
  split
  · exact Or.inl rfl
  · right
    simp only [ByteArray.size_append,ByteArray.size_extract,Nat.min_eq_left fit]
    omega
end Patchelf.Research.TrailerFrame
#print axioms Patchelf.Research.TrailerFrame.one_restore
