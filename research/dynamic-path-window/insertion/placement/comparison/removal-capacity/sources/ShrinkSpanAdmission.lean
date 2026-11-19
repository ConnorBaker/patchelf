import ShrinkWindowFrame
namespace ElfDenotation.SameRootShrink
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore NameOnly.RuntimeCore SharedDocument
open SectionVersions GapInsertion TypedGapInsertion TypedGapInsertion.ContextReads SharedLoadGeometry NamedSectionTable
instance {before : DirectBoundary.Boundary src} : Decidable (Clear before i off n) := by
  unfold Clear MetadataClear ApartSpan
  infer_instance

def windowSpan? (before : DirectBoundary.Boundary src) (i a n o : Nat) : Bool :=
  (mapped (segments before.image.programs) a n).toOption == some o && a+n ≤ 2^64 && decide (Clear before i o n)

theorem windowSpan_ok {before : DirectBoundary.Boundary src} (h : windowSpan? before i a n o = true) :
    WindowSpan before i a n o := by
  simp only [windowSpan?,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨m,b⟩,c⟩ := h
  cases k : mapped (segments before.image.programs) a n with
  | error _ => simp [k,Except.toOption] at m
  | ok off => obtain rfl : off=o := by simpa [k,Except.toOption] using m
              exact ⟨k,b,c⟩

def codeSpan? (before : DirectBoundary.Boundary src) (i : Nat) (r : Section) : Bool :=
  match before.image.programs.filter (candidate (field r .address) (field r .fileSize)) with
  | [owner] => owner.flags.val.testBit 0 && windowSpan? before i (field r .address) (field r .fileSize) (field r .offset)
  | _ => false

theorem codeSpan_ok {before : DirectBoundary.Boundary src} (h : codeSpan? before i r = true) :
    WindowSpan before i (field r .address) (field r .fileSize) (field r .offset) ∧
    ∃ owner, before.image.programs.filter (candidate (field r .address) (field r .fileSize)) = [owner] ∧
      owner.flags.val.testBit 0 = true := by
  unfold codeSpan? at h
  split at h
  next owner eq =>
    simp only [Bool.and_eq_true] at h
    exact ⟨windowSpan_ok h.2,owner,eq,h.1⟩
  next => contradiction

def shortOwner? (before : DirectBoundary.Boundary src) : Bool :=
  let d := before.image.layout.program
  let n := d.fileSize.val-16
  match before.image.programs.filter (candidate d.address.val n) with
  | [p] => p.flags.val.testBit 1 && d.address.val+n ≤ p.address.val+p.memorySize.val &&
            p.offset.val+(d.address.val-p.address.val) == d.offset.val
  | _ => false

theorem shortOwner_ok {before : DirectBoundary.Boundary src} (h : shortOwner? before = true) :
    PresealWritableOwner before.image.programs before.image.layout.program.address.val
      (before.image.layout.program.fileSize.val-16) before.image.layout.program.offset.val := by
  dsimp only [shortOwner?] at h
  split at h
  next p eq =>
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    exact ⟨p,eq,h.1.1,h.1.2,h.2⟩
  next => contradiction
end ElfDenotation.SameRootShrink
