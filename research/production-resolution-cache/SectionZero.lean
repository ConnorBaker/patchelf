import Editor.Section
import Init.Data.Slice.Array.Lemmas

namespace SectionZero
open Editor Editor.Header

/-- The active section rows and their string reads determine all named-section lookups. -/
def labels (s : Section.Scope) :=
  (s.1.toSubarray 1).toList.map fun r => (r,StringPool.lookup s.2 r.nameIndex)

private def find (xs : List (Entry × Except String ByteArray)) (name : ByteArray) : Except String (Option Entry) := do
  for (r,n) in xs do
    if (← n) == name then return some r
  return none

private theorem apply_labels (s : Section.Scope) (n : ByteArray) : find (labels s) n = s.lookup? n := by
  simp only [find,labels,Section.Scope.lookup?,Subarray.forIn_eq_forIn_toList,List.forIn_map]

theorem named {src dst : ByteArray} (old : Section.scope src = .ok a) (new : Section.scope dst = .ok b)
    (h : labels a = labels b) (name : ByteArray) : Section.named? src name = Section.named? dst name := by
  simp only [Section.named?,old,new,bind,Except.bind]
  rw [← apply_labels,← apply_labels,h]

/-- The section-zero name is the first four bytes for all ELF classes and byte orders.
    Keep the rest of the supplied SHT assignment. Further consumers may prescribe these bytes. -/
def afterName (w : Nat × ByteArray) := (w.1+4,w.2.extract 4 w.2.size)

end SectionZero
