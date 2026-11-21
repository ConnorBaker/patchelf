module
public import Patchelf.Elf.ClassCacheInvalidation
import all Patchelf.Elf.StoredNeeded
@[expose] public section

open Patchelf.Elf ClassView StoredNeeded
namespace TraceReview
/-- A late assignment cannot perturb an observation of the earlier assignment list
    if each newly traced byte has no assignment in the suffix. -/
theorem append_replay (q : Q α) (src : ByteArray) (pre post : Words)
    (seen : q.run (emit src pre) = .ok (value,reads))
    (outside : ∀ s ∈ reads, s.pos+s.len≤src.size ∧ ∀ i : Fin s.len, assigned post (s.pos+i)=none) :
    q.run (emit src (pre++post))=.ok (value,reads) := by
  apply q.replay seen
  intro s hs
  obtain ⟨fit,no⟩ := outside s hs
  apply (ByteArray.extract_eq_extract_iff_getElem (by simpa using fit) (by simpa using fit)).2
  intro i hi
  have inside : s.pos+i<src.size := by omega
  rw [at_emit inside,at_emit inside]
  have split (j) : assigned (pre++post) j = (assigned pre j).or (assigned post j) := List.findSome?_append ..
  rw [split, no ⟨i,hi⟩]
  cases assigned pre (s.pos+i) <;> rfl

attribute [local irreducible] noRuntimeCache emit assigned in
def cacheTrace (src : ByteArray) (p : CacheErasure) :
    Except String {ss // (noRuntimeCache src.size).run (p.output src) = .ok ((),ss)} := do
  let pre := p.words.take 3
  let rest := p.words.drop 3
  match seen : (noRuntimeCache src.size).run (emit src pre) with
  | .error e => throw e
  | .ok ((),ss) =>
    if h : ∀ s ∈ ss, s.pos+s.len≤src.size ∧ ∀ i : Fin s.len, assigned rest (s.pos+i)=none then
      return ⟨ss,by simpa only [pre,rest,List.take_append_drop] using append_replay (noRuntimeCache src.size) src pre rest seen h⟩
    else throw "trace intersects remaining assignments"
end TraceReview
