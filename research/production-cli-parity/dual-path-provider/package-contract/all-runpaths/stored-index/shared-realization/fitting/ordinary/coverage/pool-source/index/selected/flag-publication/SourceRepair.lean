import Patchelf.CLI.PathOccurrences
open Patchelf Elf ClassView CLI
namespace Moved.Publication

/-- Some source layouts have no eligible version-placement repair. When this
    original-only read declines, it cannot rescue any future candidate. -/
def noRepair (src raw : ByteArray) (s : PathNameSource) : Except String (PLift (∀ out,
    PathOccurrences.checkOrRepair src s raw true out=PathOccurrences.check src s raw true out ∧
    MappedPathSet.finish src s raw true out (some (PathOccurrences.repairVersion src s raw true))=
      MappedPathSet.finish src s raw true out)) := do
  match old : PathVersionPlacement.layout src s false with
  | .ok _ => throw "source supports version-placement repair"
  | .error msg => return ⟨by
    have fail (out : ByteArray) : PathOccurrences.repairVersion src s raw true out=.error msg := by
      simp [PathOccurrences.repairVersion,PathVersionPlacement.repair,old,bind,Except.bind]
    intro out
    constructor
    · cases h : PathOccurrences.check src s raw true out <;> simp [PathOccurrences.checkOrRepair,h,fail]
    · cases h : MappedPathSet.check src s raw true ((MappedPathSet.cleanup src s out).toOption.getD out) <;>
        simp [MappedPathSet.finish,h,fail,bind,Except.bind,pure,Except.pure]⟩
end Moved.Publication
