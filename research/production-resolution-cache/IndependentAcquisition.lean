import IndependentNote
import OccurrenceErase

namespace IndependentNote
open Editor Editor.Header Editor.ResolutionNote OccurrenceErase
open private segment from OccurrenceErase

/-- All compatible worlds read each original or proposed NOTE through a contiguous file
    mapping. Other worlds have no observation in the independent memory reader. -/
def contiguous (size : Nat) (ps : Array Entry) :=
  (ps.toList.filter (·.kind == 4)).all fun p => pageSizes.all fun q =>
    !(compatible ps q) || (memoryOrigin size ps p q).isSome

/-- Elect the named descriptor and the actual first result separately on each compatible
    page world, then keep the independent physical origins of their contributing records. -/
def occurrences? (src : ByteArray) : Option Bindings := do
  let m ← observe src
  let some (some desc) := m.named | none
  guard (!m.loaderByPage.reduceOption.isEmpty && m.loaderByPage.reduceOption.all (· == some desc))
  let ((pt,ps),(st,ss)) ← (readDirectory src).toOption
  guard (contiguous src.size ps)
  let (named,sections) ← sectionRecords? src ss desc
  let programs ← (ps.toList.filter (·.kind == 4)).mapM fun p =>
    segment src ps p (pageSizes.map (memoryOrigin src.size ps p)) desc
  return ⟨(pt,ps),(st,ss),named,sections,programs⟩

/-- At supported roots, the actual virtual reader requests exactly the area selected independently
    from the file header's nominal extent. -/
theorem memory_at {src : ByteArray} (ok : contiguous src.size ps) (pIn : p ∈ ps.toList.filter (·.kind == 4))
    (qIn : q ∈ pageSizes) : memory src ps p q = (memoryOrigin src.size ps p q).map (·.bytes src) := by
  have ok := List.all_eq_true.mp (List.all_eq_true.mp ok p pIn) q qIn
  cases e : memoryOrigin src.size ps p q with
  | some a => exact from_origin e
  | none =>
    have inactive : compatible ps q = false := by simpa [e] using ok
    simp [memory,e,inactive,guard,failure]

end IndependentNote
