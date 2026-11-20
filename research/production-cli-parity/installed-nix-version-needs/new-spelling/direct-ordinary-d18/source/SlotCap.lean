import WordSuffix
import SlotMapped
import SlotPlan
open Patchelf.Elf ClassView StoredNeeded MappedPathSet
open Patchelf.Research.PathRange VersionSupport.PoolRecords
namespace DirectFitting

/-- A source-bounded patch repeats the original bytes beyond the cap. -/
theorem cap_emit (src text long : ByteArray) (span : Span) (cap : Nat)
    (bound : span.pos+span.len ≤ src.size) (inside : cap < span.len)
    (patch : long = rewritePathRange (span.bytes src) 0 cap text) :
    let short : Span := ⟨span.pos,cap+1⟩
    emit src [(span,long)] = emit src [(short,rewritePathRange (short.bytes src) 0 cap text)] := by
  let short : Span := ⟨span.pos,cap+1⟩
  let bytes := rewritePathRange (short.bytes src) 0 cap text
  have fullSize : (span.bytes src).size = span.len := by
    simp only [Span.bytes,ByteArray.size_extract]; omega
  have shortSize : (short.bytes src).size = cap+1 := by
    simp only [short,Span.bytes,ByteArray.size_extract]; omega
  have n : bytes.size = cap+1 := (rewrite_size _ text _ (by omega)).trans shortSize
  have m : long.size = span.len := by rw [patch,rewrite_size _ _ _ (by omega),fullSize]
  apply same_suffix src long bytes span.pos span.len short.len (by omega) (by omega)
  rw [n,m,patch]
  have f := (pool_frame src text span 0 cap bound (by omega)).1
  simp only [Nat.zero_add,Nat.add_zero,ByteArray.extract_same,ByteArray.empty_append] at f
  rw [f]
  change bytes ++ _ = _
  congr 1
  simp only [Span.bytes,ByteArray.extract_extract,ByteArray.size_extract]
  congr 1 <;> omega

theorem SlotPlan.cap (q : SlotPlan opts src path e)
    (origin : q.slot.span.pos = q.area.pos + q.row.value.toNat) :
    emit src [(q.slot.span,q.slot.bytes)] = emit src (rangeWords src path q.area q.row.value.toNat q.slot.stop) := by
  have fit := (q.slot.licensed.1 (q.slot.span,q.slot.bytes) (by simp)).1
  change q.slot.span.pos + q.slot.span.len ≤ src.size at fit
  have inside := q.bound
  simp only [Span.bytes,ByteArray.size_extract] at inside
  simpa only [origin,rangeWords] using cap_emit src path q.slot.bytes q.slot.span q.slot.stop fit (by omega) q.patch
end DirectFitting
#print axioms DirectFitting.SlotPlan.cap
