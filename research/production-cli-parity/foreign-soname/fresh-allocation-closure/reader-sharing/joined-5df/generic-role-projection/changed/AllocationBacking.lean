import ProgramBacking
namespace Patchelf.Research.SonameAllocation
open Elf ClassView

def declaredDynamics (n : Nat) (prog : Nat → Slot → Nat) : Array Span :=
  (Array.range n).filterMap fun i =>
    if prog i .kind == 2 then some ⟨prog i .address,prog i .fileSize⟩ else none

theorem planned_extents (v : View) (dst : ByteArray) (prog : Nat → Slot → Nat)
    (fields : ∀ i < v.segments.size, v.format.field dst v.format.program (v.phBase i) = prog i) :
    v.dynamicExtents dst v.pht.pos = declaredDynamics v.segments.size prog := by
  apply Array.toList_inj.mp
  simp only [View.dynamicExtents,declaredDynamics,Array.toList_filterMap,Array.toList_range]
  have congr {xs : List Nat} {f g : Nat → Option Span} (same : ∀ i ∈ xs, f i = g i) :
      xs.filterMap f = xs.filterMap g := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.filterMap_cons,same x (by simp),ih (fun i hi => same i (by simp [hi]))]
  apply congr
  intro i hi
  rw [show v.format.field dst v.format.program (v.pht.pos+i*v.format.program.size) = prog i from
    fields i (List.mem_range.mp hi)]

end Patchelf.Research.SonameAllocation
