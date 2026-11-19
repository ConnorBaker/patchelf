import ShrinkStaticFrame
import ShrinkLoadFrame
import JoinedInsertionContext
namespace ElfDenotation.SameRootShrink
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore NameOnly.RuntimeCore SharedDocument
open SectionVersions GapInsertion TypedGapInsertion TypedGapInsertion.ContextReads SharedLoadGeometry NamedSectionTable

/-- This source profile elects a single common physical origin for each retained
section and mapped read. Alternate equal origins are deliberately outside it. -/
structure WindowSpan (before : DirectBoundary.Boundary src) (index a n o : Nat) : Prop where
  map : mapped (segments before.image.programs) a n = .ok o
  addressFits : a+n ≤ 2^64
  clear : Clear before index o n

private theorem sameWindow (file : Buffer) (ps : List Program) (a n o : Nat)
    (map : mapped (segments ps) a n = .ok o)
    (bound : a+n ≤ 2^64) (fits : o+n ≤ file.size) :
    window? file ⟨[],[]⟩ ps a n o (fun i => file.byte (o+i.val)) = true := by
  simp only [window?,map,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,true_implies,beq_iff_eq]
  refine ⟨⟨bound,fits,fits⟩,?_⟩
  intro i
  have h : o+i.val < file.size := by have := i.isLt; omega
  simp [wordAt,h,ScheduleAudit.FinalWriter.lastWrite]

theorem window_read {before : DirectBoundary.Boundary src} (frame : SpanFrame before index target) (rel : RootRows before.image.programs ps)
    (size : target.size = src.size) (span : WindowSpan (src := src) before index a n o) :
    ∃ e, mapExtent target ps a n = .ok e ∧
      extentBytes e = toByteArray (fun i : Fin n => src.byte (o+i.val)) ∧
      extentBytes e = toByteArray (fun i : Fin n => target.byte (o+i.val)) := by
  have fit : o+n ≤ target.size := size ▸ span.clear.1
  let e : Extent target ps := ⟨a,o,n,span.addressFits,(rel.map_eq a n).trans span.map,fit⟩
  have same : extentBytes e = toByteArray (fun i : Fin n => target.byte (o+i.val)) := by
    change toByteArray (fun i : Fin n => target.bytes ⟨o+i.val,by have := i.isLt; omega⟩) = _
    apply congrArg toByteArray
    funext i
    have inside : o+i.val < target.size := by have := i.isLt; omega
    simp [Buffer.byte,inside]
  exact ⟨e,mapExtent_complete e,same.trans (congrArg toByteArray (funext (frame _ _ span.clear))),same⟩

theorem code_reads {before : DirectBoundary.Boundary src} (frame : SpanFrame before index target) (rel : RootRows before.image.programs ps)
    (size : target.size = src.size) (im : Image) (programsEq : im.programs = ps)
    (selected : im.sections.rows.filter codeRow = before.image.sections.rows.filter codeRow)
    (spans : ∀ r ∈ before.image.sections.rows.filter codeRow,
      WindowSpan (src := src) before index (field r .address) (field r .fileSize) (field r .offset) ∧
      ∃ owner, before.image.programs.filter (candidate (field r .address) (field r .fileSize)) = [owner] ∧
        owner.flags.val.testBit 0 = true) :
    InsertionViews.code target im = .ok (((before.image.sections.rows.filter codeRow).map (codeMeaning src)).mergeSort fun a b => a.address ≤ b.address) := by
  have admission : (im.sections.rows.filter codeRow).all (codeRow? target ⟨[],[]⟩ im.programs) = true := by
    rw [selected]
    apply List.all_eq_true.mpr
    intro r member
    obtain ⟨span,p,old,exec⟩ := spans r member
    have select := (rel.filter (candidate (field r .address) (field r .fileSize)) (fun p h => by simp [candidate,h])).trans old
    unfold candidate at select
    simp only [codeRow?,programsEq,select,exec,Bool.true_and]
    exact sameWindow _ _ _ _ _ ((rel.map_eq _ _).trans span.map) span.addressFits (size ▸ span.clear.1)
  rw [sourceCode target im admission,selected]
  congr 2
  apply List.map_congr_left
  intro r member
  unfold codeMeaning
  rw [show (fun i : Fin (field r .fileSize) => target.byte (field r .offset+i.val)) = _ from funext (frame _ _ (spans r member).1.clear)]

end ElfDenotation.SameRootShrink
