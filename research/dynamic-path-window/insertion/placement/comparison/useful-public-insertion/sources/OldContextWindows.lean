import SourceContextWindows
import PageEffect
import WPSuccess
import RoleFacts
set_option experimental.vcgen true
namespace ElfDenotation.TypedGapInsertion.ContextReads
open Growth Growth.FormatSpec NameOnly.RuntimeCore SectionVersions SharedDocument ScheduleMaterialization ScheduleAudit Std.WP Lean.Order

private theorem noWrites (src : Buffer) : (ProgramSchedule.mk (size := src.size) [] []).emit src = src := by
  cases src with
  | mk n bytes =>
    simp only [ProgramSchedule.emit,List.nil_append,eagerBuffer_eq,applyAssignments]
    congr 1
    funext i
    simp [Buffer.byte,i.isLt]

theorem sourceCode (src : Buffer) (im : Image)
    (admit : (im.sections.rows.filter codeRow).all (codeRow? src ⟨[],[]⟩ im.programs) = true) :
    InsertionViews.code src im = .ok
      (((im.sections.rows.filter codeRow).map (codeMeaning src)).mergeSort fun a b => a.address ≤ b.address) := by
  have all := readCode src ⟨[],[]⟩ im im.programs (im.sections.rows.filter codeRow) rfl rfl admit
  rwa [noWrites] at all

theorem observed_source (oldRead : InsertionContext.observe src before watch = .ok old)
    (selected : before.image.sections.rows.filter (watchRow watch) = [row]) :
    old.watched = toByteArray (fun i : Fin watch.size => src.byte (field row .offset+i.val)) ∧
    InsertionViews.code src before.image = .ok old.code := by
  have spec : Triple (InsertionContext.observe src before watch) True (fun old =>
    old.watched = toByteArray (fun i : Fin watch.size => src.byte (field row .offset+i.val)) ∧
      InsertionViews.code src before.image = .ok old.code) (fun _ => True) := by
    unfold watchRow at selected
    simp only [InsertionContext.observe,selected]
    vcgen [require]
    all_goals first | assumption | exact beq_iff_eq.mp (by assumption)
  exact spec.post_of_ok trivial oldRead
/-- The old context and new context are compared through their actual elected observations;
neither the omitted PHT columns nor the old numeric root are frozen. -/
theorem WindowResults.retained
    (out : WindowResults src dst before root watch wr gr name got ps table)
    (oldRead : InsertionContext.observe src before watch = .ok old)
    (oldWatch : before.image.sections.rows.filter (watchRow watch) = [wr])
    (oldCode : (before.image.sections.rows.filter codeRow).all
      (codeRow? src ⟨[],[]⟩ before.image.programs) = true) :
    (∃ e, mapExtent dst ps watch.address watch.size = .ok e ∧ extentBytes e = old.watched) ∧
    ∀ im : Image, im.programs = ps → im.sections.rows = table.rows →
      InsertionViews.code dst im = .ok old.code := by
  obtain ⟨watchKept,oldCodeRead⟩ := observed_source oldRead oldWatch
  obtain ⟨extent,reads,kept,_,_⟩ := out.watchReads
  refine ⟨⟨extent,reads,kept.trans watchKept.symm⟩,?_⟩
  intro im prog rows
  have same := sourceCode src before.image oldCode
  rw [out.codeReads im prog rows,←same,oldCodeRead]

end ElfDenotation.TypedGapInsertion.ContextReads
