import SameRootShrink
import GapScalarOverlay
namespace ElfDenotation.SameRootShrink
open Growth LocalRoles RoleCore SharedDocument NameOnly.RuntimeCore ScheduleAudit ScheduleMaterialization GapInsertion

def sizeFields (before : DirectBoundary.Boundary src) (index : Nat) : List (Nat × Nat) :=
  let n := before.image.layout.program.fileSize.val-16
  let p := before.image.header.phoff.val+index*56
  let h := before.image.header.shoff.val+before.image.layout.binding.index*64
  [(p+32,n),(p+40,n),(h+32,n)]

def shiftedByte (src : Buffer) (base n q : Nat) : UInt8 :=
  if base ≤ q ∧ q < base+n then src.byte (q+16) else src.byte q

structure Source (before : DirectBoundary.Boundary src) (index : Nat) : Prop where
  selected : before.image.programs.zipIdx.filter (fun (p,_) => p.kind.val == 2) = [(before.image.layout.program,index)]
  tags : FixedRootRemoval.leadingPath (before.image.dynamic.rows.map fun r => r.1.val) = true
  tight : FixedRootRemoval.tightExtent before.image.dynamic.rows.length before.image.layout.program.fileSize.val before.image.layout.program.memorySize.val = true
  tailFits : before.image.layout.program.offset.val+(before.image.layout.program.fileSize.val-16) ≤ src.size
  pht : before.image.header.phoff.val+index*56+48 ≤ src.size
  sht : before.image.header.shoff.val+before.image.layout.binding.index*64+40 ≤ src.size

private theorem byte_shift (src : Buffer) (base size : Nat) (fit : base+(size-16) ≤ src.size) (i : Fin src.size) :
    (FixedRootRemoval.emit src base size fit).byte i.val = shiftedByte src base (size-16) i.val := by
  rw [FixedRootRemoval.emit,eagerBuffer_eq]
  unfold shiftedByte
  by_cases hit : base ≤ i.val ∧ i.val < base+(size-16)
  · have eq : base+16+(i.val-base) = i.val+16 := by omega
    simp [Buffer.byte,i.isLt,applyAssignments,Assignment.apply,Field.putBytes,hit,eq]
  · simp [Buffer.byte,i.isLt,applyAssignments,Assignment.apply,Field.putBytes,hit]

/-- A complete output-byte formula for the named action, derived from source
dimensions and the source read. All three scalar words overwrite the shift. -/
theorem construct_bytes (before : DirectBoundary.Boundary src) (s : Source before index) :
    ∃ target, construct src before = .ok target ∧ target.size = src.size ∧
      ∀ i : Fin src.size, target.byte i.val = scalarOverlay before.image.order (sizeFields before index)
        (shiftedByte src before.image.layout.program.offset.val (before.image.layout.program.fileSize.val-16)) i.val := by
  let root := before.image.layout.program
  let n := root.fileSize.val-16
  let p := before.image.header.phoff.val+index*56
  let h := before.image.header.shoff.val+before.image.layout.binding.index*64
  let parts := sizeFields before index
  have pf : p+48 ≤ src.size := s.pht
  have sf : h+40 ≤ src.size := s.sht
  have bounds (q : Nat × Nat) (member : q ∈ parts) : q.2 < 2^64 ∧ q.1+8 ≤ src.size := by
    change q ∈ [(p+32,n),(p+40,n),(h+32,n)] at member
    have fit := root.fileSize.isLt
    change root.fileSize.val < 2^64 at fit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl <;> dsimp [n] <;> omega
  let shifted := FixedRootRemoval.emit src root.offset.val root.fileSize.val s.tailFits
  have shiftedEq : FixedRootRemoval.remove src before = .ok shifted := by
    simp [FixedRootRemoval.remove,s.tags,s.tight,s.tailFits,shifted,root]
  let patch := fun (a : Nat × Nat) => wireDemand src.size a.1 8 ((scalar64 before.image.order).symm (UInt64.ofNat a.2))
  obtain ⟨fields,raw⟩ : ∃ fields, parts.mapM patch = .ok fields := by
    apply List.exists_mapM_eq_ok_iff.mpr
    rintro ⟨off,val⟩ member
    have fits := (bounds (off,val) member).2
    exact ⟨⟨8,⟨off,fits⟩,(scalar64 before.image.order).symm (UInt64.ofNat val)⟩,by simp [patch,wireDemand,fits]⟩
  have checked : parts.mapM (fun (off,value) => do
      require (value < 2^64) "word overflow"
      wireDemand src.size off 8 ((scalar64 before.image.order).symm (UInt64.ofNat value))) = .ok fields := by
    apply List.mapM_eq_ok_iff_forall₂.mpr
    have rel := List.mapM_eq_ok_iff_forall₂.mp raw
    apply List.forall₂_iff_get.mpr
    refine ⟨rel.length_eq,?_⟩
    intro i hi hj
    have fact := rel.get hi hj
    have fits := (bounds _ (List.get_mem parts ⟨i,hi⟩)).1
    cases pair : parts.get ⟨i,hi⟩ with
    | mk off val =>
      rw [pair] at fact fits
      simpa only [patch,require,fits,decide_true,↓reduceIte,Bind.bind,Except.bind,Pure.pure,Except.pure] using fact
  let target := eagerBuffer fields (fun i => shifted.byte i.val)
  refine ⟨target,?_,by simp [target,eagerBuffer_eq],?_⟩
  · simp only [construct,shiftedEq,s.selected,Bind.bind,Except.bind]
    change (do let fields ← parts.mapM patch; pure (eagerBuffer fields (fun i => shifted.byte i.val))) = _
    rw [raw]; rfl
  · intro i
    have val := scalarOverlay_eq bounds checked (fun j => byte_shift src _ _ s.tailFits j) i
    dsimp only [target]
    rw [eagerBuffer_eq]
    simpa only [Buffer.byte,i.isLt,↓reduceDIte,shifted,root] using val


end ElfDenotation.SameRootShrink
