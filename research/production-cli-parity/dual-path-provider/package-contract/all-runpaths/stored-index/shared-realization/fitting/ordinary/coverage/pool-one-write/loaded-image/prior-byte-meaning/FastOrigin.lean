import PageOrigin
import Dense
import Patchelf.Elf.ClassObjects
open Patchelf.Elf.ClassView PageOriginReview LoadedPrototype
namespace FastOrigin

private def physical : InitialByte → Option Nat
  | .file off => some off
  | _ => none

private theorem hit (s : Span) : s.overlaps ⟨x,1⟩ = decide (Inside s x) := by
  apply Bool.eq_iff_iff.mpr
  simp [Span.overlaps,Inside]; omega

private theorem concrete (ls : List LoadPages) :
    Image ls (fun x => physical (initialByte ls x)) := by
  have back (rev : List LoadPages) : Image rev.reverse (fun x => physical (initialByte rev.reverse x)) := by
    induction rev with
    | nil => exact .initial _
    | cons l rest ih =>
      rw [List.reverse_cons]
      apply Image.apply ih
      intro x
      simp only [Step,initialByte,List.foldl_append,List.foldl_cons,List.foldl_nil,hit]
      by_cases z : Inside l.zeroVA x <;> by_cases f : Inside l.fileVA x <;>
        cases read : l.readable <;> cases backed : l.hasFile <;> simp_all [physical]
  simpa using back ls.reverse

theorem address (elected : pageOrigin ls s = some off) (inside : i < s.len) :
    initialByte ls (s.pos+i) = .file (off+i) := by
  have chosen := pageOrigin_sound (w := s) (concrete ls) off elected (s.pos+i) (by unfold Inside; omega)
  cases h : initialByte ls (s.pos+i) <;> simp [h,physical] at chosen <;> congr 1 <;> omega

theorem offset (elected : pageOrigin ls s = some off) (backed : off+s.len ≤ size) (inside : i < s.len) :
    initialOffset ls size (s.pos+i) = .ok (some (off+i)) := by
  simp [initialOffset,address elected inside,show off+i < size by omega,pure,Except.pure]

theorem direct (v : View) {src : ByteArray} (elected : pageOrigin ls s = some off) (backed : off+s.len ≤ src.size) :
    v.runtimeBytes (some ls) src s.pos s.len = .ok ((Span.mk off s.len).bytes src) ∧
      ∀ i : Fin s.len, atByte src ls (s.pos+i) = .ok (((Span.mk off s.len).bytes src)[i.val]?.getD 0) := by
  constructor
  · simp [View.runtimeBytes,View.runtimeOrigin,elected,need,backed,bind,Except.bind,pure,Except.pure]
  · intro i
    have bound : off+i < src.size := by have := i.isLt; omega
    have ix : i.val < (src.extract off (off+s.len)).size := by simp [ByteArray.size_extract,Nat.min_eq_left backed]
    simp [atByte,offset elected backed i.isLt,Span.bytes,getElem?_pos (src.extract off (off+s.len)) i.val ix,
      ByteArray.getElem_extract,getElem?_pos src (off+i.val) bound,bind,Except.bind,pure,Except.pure]

/-- A covering last intersecting readable zero layer wins at each address. -/
theorem covering (last : ls.reverse.find? (fun p => p.fileVA.overlaps s || p.zeroVA.overlaps s) = some layer)
    (cover : (layer.readable && layer.zeroVA.pos ≤ s.pos && s.pos+s.len ≤ layer.zeroVA.pos+layer.zeroVA.len) = true)
    (inside : i < s.len) : initialByte ls (s.pos+i) = .zero := by
  have atX : Inside s (s.pos+i) := by unfold Inside; omega
  have step (rev : List LoadPages) (found : rev.find? (fun p => p.fileVA.overlaps s || p.zeroVA.overlaps s) = some layer) :
      initialByte rev.reverse (s.pos+i) = .zero := by
    induction rev with
    | nil => simp at found
    | cons l rest ih =>
      rw [List.reverse_cons]
      simp only [initialByte,List.foldl_append,List.foldl_cons,List.foldl_nil,hit]
      by_cases touch : (l.fileVA.overlaps s || l.zeroVA.overlaps s) = true
      · have eq : l=layer := by simpa [List.find?_cons,touch] using found
        subst l
        simp only [Bool.and_eq_true,decide_eq_true_eq] at cover
        have insideZero : Inside layer.zeroVA (s.pos+i) := by unfold Inside; omega
        simp [insideZero,cover.1.1]
      · have outsideFile : ¬ Inside l.fileVA (s.pos+i) := fun h => touch (by simp [intersects h atX])
        have outsideZero : ¬ Inside l.zeroVA (s.pos+i) := fun h => touch (by simp [intersects h atX])
        simpa [outsideFile,outsideZero,initialByte,hit] using ih (by simpa [List.find?_cons,touch] using found)
  simpa using step ls.reverse last

end FastOrigin
