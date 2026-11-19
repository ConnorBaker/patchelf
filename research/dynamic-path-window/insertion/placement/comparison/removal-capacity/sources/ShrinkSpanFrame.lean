import ShrinkBytes
import NamedRetainedSpan
namespace ElfDenotation.SameRootShrink
open Growth LocalRoles RoleCore SharedDocument NameOnly.RuntimeCore GapInsertion TypedGapInsertion

def MetadataClear (before : DirectBoundary.Boundary src) (index off width : Nat) : Prop :=
  ∀ pair ∈ sizeFields before index, ApartSpan pair.1 8 off width

def Clear (before : DirectBoundary.Boundary src) (index off width : Nat) : Prop :=
  off+width ≤ src.size ∧ MetadataClear before index off width ∧
    ApartSpan before.image.layout.program.offset.val (before.image.layout.program.fileSize.val-16) off width

/-- A retained interval is independent of all three scalar coordinates and the
shifted row stream. Source indices and widths alone determine these conditions. -/
theorem construct_frames (before : DirectBoundary.Boundary src) (s : Source before index) :
    ∃ target, construct src before = .ok target ∧ target.size = src.size ∧
      (∀ off width, Clear before index off width → ∀ j : Fin width, target.byte (off+j.val) = src.byte (off+j.val)) ∧
      (MetadataClear before index before.image.layout.program.offset.val (before.image.layout.program.fileSize.val-16) →
        ∀ j : Fin (before.image.layout.program.fileSize.val-16),
          target.byte (before.image.layout.program.offset.val+j.val) = src.byte (before.image.layout.program.offset.val+16+j.val)) := by
  obtain ⟨target,built,sz,equation⟩ := construct_bytes before s
  let base := before.image.layout.program.offset.val
  let n := before.image.layout.program.fileSize.val-16
  have atPoint (off width : Nat) (fits : off+width ≤ src.size) (clear : MetadataClear before index off width) (j : Fin width) :
      target.byte (off+j.val) = shiftedByte src base n (off+j.val) := by
    have bound : off+j.val < src.size := by have := j.isLt; omega
    rw [equation ⟨off+j.val,bound⟩]
    apply scalarOverlay_at _ rfl
    intro pair mem k same
    change pair.1+k.val = off+j.val at same
    have disjoint := clear pair mem
    rcases disjoint with left|right <;> have := k.isLt <;> have := j.isLt <;> omega
  refine ⟨target,built,sz,?_,?_⟩
  · rintro off width ⟨fit,rest,initial⟩ j
    rw [atPoint off width fit rest j]
    have hj := j.isLt
    have avoid : ¬(base ≤ off+j.val ∧ off+j.val < base+n) := by
      change base+n ≤ off ∨ off+width ≤ base at initial
      omega
    simp only [shiftedByte,ite_eq_right avoid]
  · intro clear j
    rw [atPoint base n s.tailFits clear j]
    have hit : base ≤ base+j.val ∧ base+j.val < base+n := by have := j.isLt; omega
    simp only [shiftedByte,ite_eq_left hit]
    apply congrArg src.byte
    omega
end ElfDenotation.SameRootShrink
