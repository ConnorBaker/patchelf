import Joined

open Patchelf Patchelf.Elf Patchelf.CLI ClassView MappedPathSet StoredNeeded
open StoredRunpath RetagPackage CanonicalFitting PackageRpath.Fitting
namespace OrdinaryRetained

def slot (s : Selection) := Span.mk (s.poolAt+s.lo) (s.hi-s.lo+1)
def fields (s : Selection) (src text : ByteArray) : Words :=
  (slot s,rewritePathRange ((slot s).bytes src) 0 (s.hi-s.lo) text) :: tagPlan s

theorem same (s : Selection) (src text : ByteArray) (ordered : s.lo ≤ s.hi)
    (room : s.poolAt+s.hi < src.size) (tagRoom : s.tagAt+8 ≤ src.size)
    (tagFrame : Licensed src (tagPlan s) [slot s]) :
    emit src (fields s src text) = s.image {forceRpath := true} src text := by
  let tag := emit src (tagPlan s)
  let n := s.hi - s.lo
  have bound : s.poolAt+s.lo+n = s.poolAt+s.hi := by dsimp [n]; omega
  have localFit := localized tag text (s.poolAt+s.lo) n (by simpa only [bound,tag,emit_size] using room)
  have frame := emit_read tagFrame (List.mem_singleton_self _)
  change oneCopy tag (s.poolAt+s.lo) (rewritePathRange ((Span.mk (s.poolAt+s.lo) (n+1)).bytes src) 0 n text) = _
  rw [show slot s = ⟨s.poolAt+s.lo,n+1⟩ from rfl] at frame
  rw [← frame]
  rw [← localFit,bound]
  simp only [tag,tagPlan,Selection.image,ite_true]
  split
  · rfl
  · rw [emitted tagRoom]; rfl

#print axioms same
end OrdinaryRetained
