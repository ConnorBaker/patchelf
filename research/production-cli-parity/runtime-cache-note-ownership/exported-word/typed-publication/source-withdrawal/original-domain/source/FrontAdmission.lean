import FrontWatch
import FrontGroups
import NumericSource
import WatchedWithdraw
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
namespace Patchelf.Research.WithdrawInput
open CacheOmit
def References (src : ByteArray) (n : RuntimeCacheNote) (k : CacheWord.Keys) : Prop :=
  (k.old.size == 32 && k.live.size == 32 && k.old != k.live &&
    CacheWord.occurs (n.descriptor.bytes src) k.old && CacheWord.occurs src k.live) ∧
  (List.range (src.size+1)).all fun i =>
    i+32 > src.size || src.extract i (i+32) != k.old ||
      (n.descriptor.pos ≤ i && i+32 ≤ n.descriptor.pos+n.descriptor.len)
instance : Decidable (References src n k) := by unfold References; infer_instance
structure Input (src : ByteArray) (both : Bool) (q : Span) (keys : CacheWord.Keys) where
  a : Owner src
  g : Geometry src (a.words both) a.n.segment
  areas : Apps.Origins
  initial : Apps.origins src [q] = .ok areas
  header : Licensed src (a.words both) HeaderRead
  license : Licensed src (a.words both) (areas.flatMap Prod.snd)
  sharing : areas.any (fun (_,as) => as.any (·.overlaps a.n.record))
  refs : References src a.n keys
theorem Input.admits (i : Input src both q keys) :
    ∃ result, watch src both [q] = .ok result ∧ result.1.words=i.a.words both ∧
      CacheWord.note src=.ok i.a.n ∧
      (result.1.areas.any fun (_,ss) => ss.any (·.overlaps i.a.n.record)) = true ∧
      CacheWord.keySource src i.a.n keys=.ok () ∧ Ready (withdrawal src result.1.words) := by
  obtain ⟨r,hr,hw,ha⟩ := originalWatch i.g i.a.selected i.initial i.header i.license
  refine ⟨r,hr,hw,i.a.note,ha ▸ i.sharing,?_,?_⟩
  · obtain ⟨keys,other⟩ := i.refs
    simp [CacheWord.keySource,keys,other,need,bind,Except.bind,pure,Except.pure]
  · rw [hw]
    simpa only [withdrawal,i.a.note,bind,Except.bind] using withdrawReady i.g
def original (src : ByteArray) (both : Bool) (q : Span) (keys : CacheWord.Keys) :
    Except String (Input src both q keys) := do
  let a ← sourceOwner src
  let ws := a.words both
  let g ← sourceGeometry src ws a.n.segment
  let ⟨as,h⟩ ← marked (Apps.origins src [q])
  let ⟨hdr⟩ ← fact (Licensed src ws HeaderRead) "header field shares an assignment"
  let ⟨licensed⟩ ← fact (Licensed src ws (as.flatMap Prod.snd)) "watch shares an assignment"
  let ⟨share⟩ ← fact (as.any (fun (_,ss) => ss.any (·.overlaps a.n.record))=true) "watch outside cache"
  let ⟨refs⟩ ← fact (References src a.n keys) "reference occurrence ownership"
  return ⟨a,g,as,h,hdr,licensed,share,refs⟩
end Patchelf.Research.WithdrawInput
#print axioms Patchelf.Research.WithdrawInput.Input.admits
