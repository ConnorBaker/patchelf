import StopStep
namespace Patchelf.Research.FreshPath
open Elf CLI

def initialPathState (src : ByteArray) (pe : ParsedElf) : FlagFileState :=
  ⟨ProgramEditSource.ofInput src pe,none,none⟩

theorem flag_path_step (opts : Options) (text src out : ByteArray) (pe target : ParsedElf)
    (orig : parse src = .ok pe) (parsed : parse out = .ok target)
    (reads : pathProgramReads src pe.elf = #[])
    (reloc : ClassView.retainRuntimeRelocations src out = .ok ())
    (ordinary : flagPathResult opts (initialPathState src pe) text = .ok (.bytes out)) :
    (flagReplacePathBytes opts text).run (initialPathState src pe) =
      pure ((),⟨⟨out,target,#[],none⟩,none,none⟩) := by
  have step := StopStep.lifted src out pe target orig parsed reads reloc
  change (flagStep (flagPathResult opts (initialPathState src pe) text) .path).run _ = _
  rw [ordinary]
  funext w
  conv => lhs; whnf
  change (dite ((out == src && (none : Option ByteArray).isNone) = true) _ _ : FlagRun Unit) _ w = _
  by_cases eq : (out == src) = true
  · have ident : out = src := by
      cases out with | mk a =>
        cases src with | mk b =>
          change (a == b) = true at eq
          exact congrArg ByteArray.mk (by simpa using eq)
    subst out
    rw [orig] at parsed
    cases parsed
    rw [dif_pos (by simp [eq])]
    simp only [initialPathState,ProgramEditSource.ofInput,reads]
    rfl
  · rw [dif_neg (by simpa using eq)]
    dsimp only [initialPathState]
    rw [show (OldSections.Edit.path == .path) = true from rfl,step]
    rfl
end Patchelf.Research.FreshPath
#print axioms Patchelf.Research.FreshPath.flag_path_step
