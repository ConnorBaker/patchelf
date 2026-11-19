import MappedScheduleRead
namespace ElfDenotation.TypedGapInsertion.ContextReads
open Growth Growth.FormatSpec NameOnly.RuntimeCore SectionVersions SharedDocument

abbrev codeRow (r : Section) := field r .kind == 1 && (field r .flags).testBit 1 && (field r .flags).testBit 2

def codeMeaning (src : Buffer) (r : Section) : InsertionViews.CodeRange :=
  ⟨field r .address,toByteArray (fun i : Fin (field r .fileSize) => src.byte (field r .offset+i.val))⟩

def codeRow? (src : Buffer) (w : ProgramSchedule src.size) (ps : List Program) (r : Section) : Bool :=
  let address := field r .address
  let size := field r .fileSize
  match ps.filter (fun p => p.kind.val == 1 && p.address.val ≤ address && address+size ≤ p.address.val+p.fileSize.val) with
  | [p] => p.flags.val.testBit 0 && window? src w ps address size (field r .offset)
      (fun i => src.byte (field r .offset+i.val))
  | _ => false

private theorem readSorted {rows : List Section} {read : Section → Except String InsertionViews.CodeRange}
    {expected : Section → InsertionViews.CodeRange}
    (agree : ∀r∈rows, read r = .ok (expected r)) :
    (do let xs ← rows.mapM read
        return xs.mergeSort (fun a b => a.address ≤ b.address)) =
      .ok ((rows.map expected).mergeSort fun a b => a.address ≤ b.address) := by
  have all : rows.mapM read = .ok (rows.map expected) := by
    apply List.mapM_eq_ok_iff_forall₂.mpr
    apply List.forall₂_iff_get.mpr
    refine ⟨by simp,?_⟩
    intro i hi hj
    simp only [List.get_eq_getElem,List.getElem_map]
    exact agree _ (List.getElem_mem hi)
  rw [all]
  rfl

/-- Actual executable code-view, including the executable LOAD selector, and the complete
section/LOAD byte agreement. The source-elected code rows may share PHT or symbol bytes. -/
theorem readCode (src : Buffer) (w : ProgramSchedule src.size) (im : Image) (ps : List Program)
    (elected : List Section) (programs : im.programs = ps)
    (sections : im.sections.rows.filter codeRow = elected)
    (admit : elected.all (codeRow? src w ps) = true) :
    InsertionViews.code (w.emit src) im = .ok
      ((elected.map (codeMeaning src)).mergeSort fun a b => a.address ≤ b.address) := by
  subst ps
  unfold InsertionViews.code
  change (do let ranges ← (im.sections.rows.filter codeRow).mapM _
             return ranges.mergeSort (fun (a b : InsertionViews.CodeRange) => a.address ≤ b.address)) = _
  rw [sections]
  apply readSorted
  intro row member
  have yes := List.all_eq_true.mp admit row member
  unfold codeRow? at yes
  dsimp only at yes
  split at yes
  · rename_i p selected
    simp only [Bool.and_eq_true] at yes
    obtain ⟨e,mapped,kept,bounded,wire⟩ := readWindow _ _ _ _ _ _ _ yes.2
    simp [mapped,selected,Bind.bind,Except.bind,yes.1,bounded,kept,wire,require,codeMeaning,Pure.pure,Except.pure]
  · contradiction

end ElfDenotation.TypedGapInsertion.ContextReads
