import RuntimeTrailingRemoval
import StrippedRemovalEffect
namespace ElfDenotation.RuntimeTrailingRemoval
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore LocalRoles
open SharedFormat SharedDocument UsefulConstruction

theorem runtime_eq_old (source : Buffer) : runtime source = StrippedRemoval.runtime source := rfl

/-- SAME row inverse, two materializations, extensionally equal as actual Buffers. -/
theorem emit_eq_old : emit source order base last fit = TrailingPathRemoval.emit source order base last fit := by
  simp only [emit,TrailingPathRemoval.emit,ScheduleMaterialization.eagerBuffer_eq,
    ScheduleAudit.applyAssignments,ScheduleAudit.Assignment.apply,
    Span.update,Span.field,stop,TrailingPathRemoval.stop]

theorem remove_eq_old (sourceRead : DirectBoundary.readBoundary source = .ok before)
    (g : StrippedRemoval.Resources before kept last) :
    remove source = StrippedRemoval.remove source := by
  obtain ⟨fit,built,_⟩ := StrippedRemoval.wire before g
  obtain ⟨choice,accepted⟩ := StrippedRemoval.admits g
  have all : kept.reverse.all retained = true := by
    simp only [List.all_eq_true,List.mem_reverse,retained,Bool.and_eq_true,bne_iff_ne]
    exact g.unique
  have head := (source_row_stages before).1
  have decoded := NeededSourceFacts.source_payload before
  change SharedDynamicFormat.decode owners source before.image.order before.image.programs = .ok before.image.dynamic at decoded
  have layout : 64 ≤ before.image.layout.program.offset.val+kept.length*16 ∧
      Apart before.image.header.phoff.val (before.image.header.phnum.val*56)
        (before.image.layout.program.offset.val+kept.length*16) 8 ∧
      Apart before.image.dynamic.pool.offset before.image.dynamic.pool.size
        (before.image.layout.program.offset.val+kept.length*16) 8 := ⟨g.header,g.pht,g.pool⟩
  simp only [StrippedRemoval.remove,sourceRead,accepted,Bind.bind,Except.bind,built]
  simp only [remove,head,Bind.bind,Except.bind,before.programsRead,decoded,before.image.layout.programSelected,
    g.rows,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,
    List.length_reverse,all]
  dsimp [StrippedRemoval.position] at fit
  rcases g.path with path|path <;>
    simp [path,require,fit,layout,Pure.pure,Except.pure,emit_eq_old,StrippedRemoval.position]
/-- Transport any already established output observation; this is comparison-only. -/
theorem observations_eq_old (sourceRead : DirectBoundary.readBoundary source = .ok before)
    (g : StrippedRemoval.Resources before kept last) (observe : Buffer → α) :
    (remove source).map observe = (StrippedRemoval.remove source).map observe :=
  congrArg (Except.map observe) (remove_eq_old sourceRead g)
end ElfDenotation.RuntimeTrailingRemoval
