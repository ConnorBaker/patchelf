import RestoreGap
import EncodedGap
import OwnedExtent
open Patchelf.Elf Encoder FileTrailer
namespace FixedOrigin

private def require (p : Prop) [Decidable p] (reason : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error reason

abbrev ReopenedGap (src : ByteArray) (e t : ElfFile) (r : Interval) :=
  ∃ out, restore src e (split src e) (encodeBody t) = .ok out ∧ r.stop ≤ out.size ∧
    out.extract r.start r.stop = src.extract r.start r.stop ∧
    (out = encodeBody t ∨ out = src.copySlice r.start (encodeBody t) r.start (r.stop-r.start))

structure GapResources (src : ByteArray) (e t : ElfFile) (r : Interval) : Type where
  model : OwnedModel t
  body : (split src e).body = src
  single : (split src e).holes.filter (hasData src) = #[r]
  ordered : r.start ≤ r.stop
  oldFit : r.stop ≤ src.size
  bounded : (plannedOwnership t).stop ≤ encodedFileSize t
  free : (plannedOwnership t).ranges.any (fun span => r.start < span.stop && span.start < r.stop) = false
  clear : Clear t r

theorem GapResources.reopens (q : GapResources src e t r) : ReopenedGap src e t r := by
  obtain ⟨read,geometry⟩ := q.model.reopen
  exact restoreGap q.body read (by simpa [geometry,encodeBody_size_eq] using q.bounded)
    q.single (by simpa [geometry] using q.free) q.ordered q.oldFit
    (by simpa only [encodeBody_size_eq] using q.clear.1) (encodeBody_gap q.clear)

def captureGap (src : ByteArray) (e t : ElfFile) :
    Except String ((r : Interval) × GapResources src e t r) := do
  let m ← readOwnedModel t
  let part := split src e
  let ⟨body⟩ ← require (part.body = src) "separate original suffix"
  match hs : part.holes.filter (hasData src) with
  | #[r] =>
    let own := plannedOwnership t
    let ⟨limits⟩ ← require (r.start ≤ r.stop ∧ r.stop ≤ src.size ∧ own.stop ≤ encodedFileSize t)
      "unbounded original gap or planned body"
    let ⟨apart⟩ ← require (own.ranges.any (fun span => r.start < span.stop && span.start < r.stop) = false)
      "planned owner overlaps original gap"
    let ⟨clear⟩ ← require (Clear t r) "planned encoder writes at original gap"
    return ⟨r,⟨m,body,hs,limits.1,limits.2.1,limits.2.2,apart,clear⟩⟩
  | _ => throw "expected one nonzero original gap"
def certifyGap (src : ByteArray) (e t : ElfFile) :
    Except String ((r : Interval) × PLift (ReopenedGap src e t r)) := do
  let ⟨r,q⟩ ← captureGap src e t
  return ⟨r,⟨q.reopens⟩⟩
end FixedOrigin
#print axioms FixedOrigin.certifyGap
