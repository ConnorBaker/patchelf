import SlotPlan
import FlagPathStep
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.CLI
open Patchelf.Research.FreshPath
namespace Patchelf.Research.FittingSlot

theorem resumeDirect (opts : Options) (pe target : ParsedElf)
    (q : DirectFitting.SlotPlan opts src text pe.elf) (parsed : parse src = .ok pe)
    (reopened : parse (emit src [(q.slot.span,q.slot.bytes)]) = .ok target)
    (reads : pathProgramReads src pe.elf = #[])
    (rel : retainRuntimeRelocations src (emit src [(q.slot.span,q.slot.bytes)]) = .ok ())
    (mode : q.row.tag = if opts.forceRpath then DynTag.rpath else .runpath) :
    (flagReplacePathBytes opts text).run (initialPathState src pe) =
      pure ((),⟨⟨emit src [(q.slot.span,q.slot.bytes)],target,#[],none⟩,none,none⟩) := by
  apply flag_path_step opts text src _ pe target parsed reopened reads rel
  simpa [flagPathResult,initialPathState,ProgramEditSource.ofInput,q.single,mode] using q.result.1

end Patchelf.Research.FittingSlot
#print axioms Patchelf.Research.FittingSlot.resumeDirect
