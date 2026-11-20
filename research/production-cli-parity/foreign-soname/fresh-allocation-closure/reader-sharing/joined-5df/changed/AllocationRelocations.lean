import Relocations
import AllocationBacking
import SonameAllocationGeometry
import FreshDual

namespace Patchelf.Research.SonameAllocation
open Elf ClassView DirectRelocations SourceStage ClassWrites ProductionInsertion

def wireRefs (rows : Rows) : List (Nat × Nat) :=
  roles.filterMap fun p => do
    let a ← (coord rows p.1).toOption.join
    let n ← (required rows p.2).toOption
    guard (n != 0)
    return (a,n)

private theorem elected {r a n} (h : Selected r a n) : (a,n) ∈ wireRefs r := by
  obtain ⟨p,mem,addr,len,nz⟩ := h
  exact List.mem_filterMap.mpr ⟨p,mem,by simp [addr,len,nz,Except.toOption,guard]⟩

def Clear (v : View) (src payload : ByteArray) (p : PathPlacement) (s : Span) : Prop :=
  s.pos+s.len ≤ src.size ∧ Apart s ⟨p.off,payload.size⟩ ∧ ∀ a ∈ p.assignments v, Apart s a.span

local instance (v : View) (src payload : ByteArray) (p : PathPlacement) (s : Span) :
    Decidable (Clear v src payload p s) := by unfold Clear Apart; infer_instance

theorem clear_bytes {v src payload area p pool mid} (g : Geometry v src payload area p)
    (hmid : originalStage v src p pool payload = .ok mid) (s : Span) (c : Clear v src payload p s) :
    s.bytes (copyPool payload mid p.off) = s.bytes src := by
  obtain ⟨_,⟨_,built,size,_,_,frame⟩⟩ := allocated v src payload area p pool 1 g
  cases Except.ok.inj (built.symm.trans hmid)
  have fit := c.1
  unfold Span.bytes
  apply (ByteArray.extract_eq_extract_iff_getElem (size ▸ fit) fit).mpr
  intro i hi
  have outside := c.2.1
  obtain h|h := outside <;> (
    have eq := frame (s.pos+i) (by dsimp only at h; omega) (fun a ha => by
      have x := c.2.2 a ha; unfold Apart at x; omega)
    simpa [getElem?_pos,show s.pos+i < src.size by omega,
      show s.pos+i < (copyPool payload mid p.off).size by omega] using eq)

structure Wire (v w : View) (src payload : ByteArray) (p : PathPlacement)
    (prog : Nat → Slot → Nat) (q : Nat × Nat) where
  span : Span
  old : v.backing src q.1 q.2 = .ok span
  planned : w.backingWith src.size prog q.1 q.2 = .ok span
  clear : Clear v src payload p span

def readWire (v w : View) (src payload : ByteArray) (p : PathPlacement)
    (prog : Nat → Slot → Nat) (q : Nat × Nat) : Except String (Wire v w src payload p prog q) := do
  let ⟨span,old⟩ ← StoredNeeded.marked (v.backing src q.1 q.2)
  let ⟨other,read⟩ ← StoredNeeded.marked (w.backingWith src.size prog q.1 q.2)
  let ⟨same⟩ ← FreshSoname.requireFact (other = span) "relocation LOAD mapping changes"
  let ⟨clear⟩ ← FreshSoname.requireFact (Clear v src payload p span) "relocation bytes overlap allocation"
  return ⟨span,old,same ▸ read,clear⟩

private theorem sameBytes (v w : View) (dst : ByteArray) (fmt : w.format = v.format)
    (base : w.pht.pos = v.pht.pos) (num : w.segments.size = v.segments.size) (a n : Nat) :
    w.runtimeBytes none dst a n = v.runtimeBytes none dst a n := by
  have back : w.backing dst a n = v.backing dst a n := by
    unfold View.backing
    simp only [View.phBase,fmt,base]
    unfold View.backingWith
    simp (config := {iota := false}) only [num]
  change (match w.backing dst a n with | .ok span => pure (span.bytes dst) | .error e => throw e) = _
  rw [back]
  rfl

private theorem sameObservation (v w : View) (dst : ByteArray) (fmt : w.format = v.format)
    (base : w.pht.pos = v.pht.pos) (num : w.segments.size = v.segments.size) (rows : Rows) :
    w.observeRelocationRows dst none rows sample = v.observeRelocationRows dst none rows sample := by
  simp (config := {iota := false}) only [View.observeRelocationRows,fmt,sameBytes v w dst fmt base num]

theorem selected_records {v w src payload area p pool mid} (g : Geometry v src payload area p)
    (hmid : originalStage v src p pool payload = .ok mid) (fmt : w.format = v.format)
    (base : w.pht.pos = v.pht.pos) (num : w.segments.size = v.segments.size)
    (prog : Nat → Slot → Nat) (old new : Rows)
    (coords : ∀ k ∈ tags, coord old k = coord new k)
    (sources : ∀ q ∈ wireRefs old, Nonempty (Wire v w src payload p prog q))
    (fields : ∀ i < w.segments.size, w.format.field (copyPool payload mid p.off)
      w.format.program (w.phBase i) = prog i) :
    w.observeRelocationRows (copyPool payload mid p.off) none new sample =
      v.observeRelocationRows src none old sample := by
  let dst := copyPool payload mid p.off
  obtain ⟨_,⟨_,built,sz,_,_,_⟩⟩ := allocated v src payload area p pool 1 g
  cases Except.ok.inj (built.symm.trans hmid)
  rw [sameObservation v w dst fmt base num new]
  symm
  apply observe_eq _ _ _ _ _ _ coords
  intro a n selection
  obtain ⟨wire⟩ := sources _ (elected selection)
  rw [←sameBytes v w dst fmt base num]
  have back := (planned_backing w dst _ prog sz fields a n).trans wire.planned
  simp only [View.runtimeBytes,View.runtimeOrigin,wire.old,back]
  exact congrArg Except.ok (clear_bytes g hmid wire.span wire.clear).symm

end Patchelf.Research.SonameAllocation
