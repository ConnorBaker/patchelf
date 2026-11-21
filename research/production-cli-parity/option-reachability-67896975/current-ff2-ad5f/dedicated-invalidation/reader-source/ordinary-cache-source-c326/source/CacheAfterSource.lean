import CacheFreeSource
open Patchelf Elf ClassView StoredNeeded I386Image
namespace CacheRemoval
/-- A change outside the cache assignments leaves their original overlap
licence valid, including equal-value overlaps with retained reads. -/
theorem changeSource (h : Licensed src ws reads) (sameSize : dst.size=src.size)
    (frame : ∀ w∈ws,w.1.bytes dst=w.1.bytes src) : Licensed dst ws reads := by
  constructor
  · intro w hw
    have data := h.1 w hw
    exact ⟨sameSize ▸ data.1,data.2⟩
  · intro s hs
    have read := h.2 s hs
    refine ⟨sameSize ▸ read.1,?_⟩
    intro w hw j lower upper
    have data := h.1 w hw
    have bytes := frame w hw
    have point := (ByteArray.extract_eq_extract_iff_getElem (sameSize ▸ data.1) data.1).mp bytes
      j.val (by simpa only [data.2.1] using j.isLt)
    have inside : w.1.pos+j.val<src.size := by have := j.isLt; omega
    rw [getElem?_pos dst (w.1.pos+j.val) (sameSize ▸ inside),point,←getElem?_pos src (w.1.pos+j.val) inside]
    exact read.2 w hw j lower upper

/-- All additional premises are licences over the original source. -/
theorem changedCacheLicence (p : CacheErasure)
    (cache : Licensed src p.words p.reads) (dep : Licensed src ds p.cells) :
    Licensed (emit src ds) p.words p.reads := by
  apply changeSource cache emit_size
  intro w hw
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hw
  exact emit_read dep hs
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
theorem unchangedCacheWords (p : CacheErasure) (dep : Licensed src ds p.cells) :
    (p.words.all (fun w => w.1.bytes (emit src ds)==w.1.bytes src))=true := by
  apply List.all_eq_true.mpr
  intro w hw
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hw
  rw [emit_read dep hs]
  exact beq_self_eq_true _
/-- The two guards preceding actual noRuntimeCache derive from an original
licence; they do not demand a future candidate licence. -/
def overwriteResources (src : ByteArray) (p : {p : CacheErasure // Licensed src p.words p.reads}) (ds : Words) :
    Except String (PLift (((emit src ds).size==src.size && p.val.words.all (fun w =>
      w.1.bytes (emit src ds)==w.1.bytes src))=true ∧ Licensed (emit src ds) p.val.words p.val.reads)) := do
  if dep : Licensed src ds p.val.cells then
    return ⟨by simp only [emit_size,beq_self_eq_true,unchangedCacheWords p.val dep,Bool.and_self],
      changedCacheLicence p.val p.property dep⟩
  else throw "dependency assignments conflict with original cache storage"
end CacheRemoval
#print axioms CacheRemoval.changedCacheLicence

#print axioms CacheRemoval.overwriteResources
