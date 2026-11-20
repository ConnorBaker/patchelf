import FirstChooser
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.CLI
namespace Patchelf.Elf.ResolutionCache.Phases
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

def cachedState (src : ByteArray) (pe : ParsedElf) (frame : NoteFrame) : FlagFileState :=
  ⟨⟨src,pe,#[],none⟩,none,some frame⟩

theorem after_drop (src out text : ByteArray) (pe next : ParsedElf) (frame : NoteFrame) (opts : Options)
    (diff : src ≠ out) (parsed : parse out = .ok next)
    (keep : retainRuntimeRelocations src out = .ok ())
    (writer : flagPathResult opts (cachedState src pe frame) text = .ok (.bytes out)) :
    (flagReplacePathBytes opts text).run (cachedState src pe frame) =
      pure ((),cachedState out next frame) := by
  have neq : (out == src) = false := by simpa using Ne.symm diff
  have restore (u : Bool) (s : String) : restorePathProgramReadsIn #[] next.elf out u s = .ok out := rfl
  have step : (ProgramEditSource.mk src pe #[] none).step out true =
      .ok ⟨out,next,#[],none⟩ := by
    unfold ProgramEditSource.step
    simp only [neq,Bool.false_and,Bool.false_eq_true,↓reduceIte,parsed,Except.mapError,
      Option.isNone_none,Bool.true_or,beq_self_eq_true,restore,keep,bind,Except.bind,pure,Except.pure]
  change (flagStep (flagPathResult opts (cachedState src pe frame) text) .path).run _ = _
  rw [writer]
  funext w
  conv => lhs; whnf
  change (dite ((out == src && (none : Option ByteArray).isNone) = true) _ _ : FlagRun Unit) _ w = _
  rw [dif_neg (by simp [neq])]
  dsimp only [cachedState]
  rw [show (OldSections.Edit.path == .path) = true from rfl,step]
  rfl
end Patchelf.Elf.ResolutionCache.Phases
