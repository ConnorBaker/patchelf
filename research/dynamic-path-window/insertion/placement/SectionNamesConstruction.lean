import SectionNamesFrames
import GapReusingSections
namespace ElfDenotation.GapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore SectionVersions UsefulConstruction

/-- Finite source checks certify the actual emitted named table. -/
theorem construct_named_table
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (sourceAt : before.image.sections.rows[before.image.header.shstrndx.val]? = some pool) :
    let fields := sourceFields true source before mode path rx rw relro ri wi li di sym got ss ps
    GapReusingSections.keepsSections source before.image fields = true →
    keepsBytes source before.image.order fields
      (before.image.header.shoff.val+before.image.header.shstrndx.val*64) 64 = true →
    keepsBytes source before.image.order fields (field pool .offset) (field pool .fileSize) = true →
    ∃ target, ∃ table : Table target before.image.order before.image.header,
      constructReusing source before mode path = .ok target ∧
      readTable target before.image.order before.image.header = .ok table ∧
      table.names = before.image.sections.names := by
  intro fields keptFields keptPoolRow keptPoolBytes
  obtain ⟨target,built,sameSize,overlay⟩ := construct_claimed_overlay c
  obtain ⟨table,_,sameRows,_⟩ := SectionNamesTransport.source_table before
  have tableAt : table.rows[before.image.header.shstrndx.val]? = some pool := by
    simpa only [sameRows] using sourceAt
  have poolEq : pool = table.namesPool := Option.some.inj
    (tableAt.symm.trans (Editor.table_names_pool table).1)
  have checked := (Editor.table_names_pool table).2
  rw [← poolEq] at checked
  unfold checkPool ElfDenotation.require at checked
  dsimp only at checked
  split at checked
  next valid =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at valid
    have poolKind : field pool .kind ≠ 8 := by omega
    have poolFit : field pool .offset+field pool .fileSize ≤ source.size := by omega
    have bound (i : Nat) (hi : i < before.image.sections.rows.length) :
        before.image.header.shoff.val+i*64+64 ≤ source.size := by
      exact (source_row_wire source _ _ _ _ (source_section_row before i hi)).1
    have shstrBound := (List.getElem?_eq_some_iff.mp sourceAt).1
    obtain ⟨rows,read,names,_⟩ := SectionNamesTransport.readNames_of_frames (target := target) before pool sourceAt
      (by omega) (by
        intro i hi j outside
        exact (overlay _ (by have := bound i hi; omega) (Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩)))).trans
          (GapReusingSections.keepsSections_point keptFields i hi j outside)) (by
        intro j
        exact (overlay _ (by have := bound _ shstrBound; omega)
          (Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩)))).trans (by simpa [keepsBytes] using List.all_eq_true.mp keptPoolRow j.val (List.mem_range.mpr j.isLt))) (by
        intro i
        exact (overlay _ (by omega) (Or.inr (Or.inr (Or.inr
          ⟨pool,List.mem_of_getElem? sourceAt,poolKind,by omega,by omega⟩)))).trans (by simpa [keepsBytes] using List.all_eq_true.mp keptPoolBytes i.val (List.mem_range.mpr i.isLt)))
    have attached {α : Type} {action : Except String α} {value : α}
        (success : action = .ok value) : MonadAttach.attach action = .ok ⟨value,success⟩ := by
      subst action; rfl
    refine ⟨target,⟨rows,read,pool,before.image.sections.names,names⟩,built,?_,rfl⟩
    unfold readTable
    rw [attached read]
    simp only [Bind.bind,Except.bind]
    rw [attached names]
    rfl
  next rejected => cases checked
end ElfDenotation.GapInsertion
