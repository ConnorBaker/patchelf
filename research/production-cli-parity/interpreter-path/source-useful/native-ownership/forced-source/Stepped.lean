import Retained
namespace Patchelf.Research.TinyInterpreter
open Elf CLI
def completed (src : ByteArray) : ProgramEditSource :=
  ⟨output, moved, #[watched src], some (newPath,1)⟩

private theorem withoutPool (src : ByteArray) : pathProgramReads src original = #[] := by
  have no : original.dynstrIdx = none := by decide +kernel
  simp [pathProgramReads,programReadsIn,no]

private theorem noPool : poolView original = none := by
  have no : original.dynstrIdx = none := by decide +kernel
  simp [poolView,no]

private theorem noNewPool : poolView proposed = none := by
  have no : proposed.dynstrIdx = none := by decide +kernel
  simp [poolView,no]

private theorem viewPath : InterpSection.visible newPath = newPath := by decide +kernel
private theorem occ : original.phdrs.countP (fun p => p.type == Layout.PhType.PT_INTERP) = 1 := by decide +kernel
private theorem active : proposed.phdrs.filter (fun p => p.type == Layout.PhType.PT_INTERP) = #[proposed.phdrs[0]] := by with_unfolding_all rfl
private theorem name : (proposed.interp.bind Run.readInterpPath == some newPath) = true := by decide +kernel
private theorem self (b : ByteArray) : (b == b) = true := by cases b with | mk xs => exact beq_self_eq_true xs

set_option maxRecDepth 8192 in
set_option linter.unusedSimpArgs false in
private theorem checked (src out : ByteArray)
    (owners : interpreterProgramReads src original newPath = #[watched src])
    (got : restorePathProgramReadsIn #[watched src] proposed out false ".interp" = .ok out)
    (bound : programInterpreterDesignates out proposed.phdrs[0] newPath = true)
    (readOut : parse out = .ok moved) :
    (ProgramEditSource.ofInput src parsed).step out (setInterp := some newPath) =
      .ok ⟨out,moved,#[watched src],some (newPath,1)⟩ := by
  have cleared := withoutPool src
  delta ProgramEditSource.step
  simp (config := {zeta := true}) only [ProgramEditSource.ofInput,show parsed.elf = original from rfl,
    show moved.elf = proposed from rfl, ↓cleared,↓owners,↓got,↓readOut,↓noPool,↓noNewPool,
    ↓active,↓name,↓occ,↓bound,↓viewPath,
    Except.mapError,Bind.bind,Except.bind,Pure.pure,Except.pure,Option.isNone_some,
    Bool.and_false,Bool.false_eq_true,if_false,Bool.false_or,Option.isSome_some,self]
  have empty (p : PathProgramRead → Bool) : (#[] : Array PathProgramRead).any p = false := by
    cases hp : (#[] : Array PathProgramRead).any p with
    | false => rfl
    | true => obtain ⟨_, bad, _⟩ := Array.any_eq_true'.mp hp; simp at bad
  have kept (r : PathProgramRead) : #[r].filter (fun _ => true) = #[r] := by with_unfolding_all rfl
  simp only [Array.filter_empty,↓empty,Bool.not_false,↓kept,Array.empty_append]
  erw [got]
  simp only [↓self,if_true,↓one,↓bound,Bind.bind,Except.bind,Pure.pure,Except.pure]
  with_unfolding_all rfl

theorem stepped (src : ByteArray)
    (owners : interpreterProgramReads src original newPath = #[watched src])
    (old : (src.toByteSlice 291 292).toByteArray = ⟨#[0]⟩) :
    (ProgramEditSource.ofInput src parsed).step output (setInterp := some newPath) = .ok (completed src) :=
  checked src output owners (retained src old) designation reopened

#print axioms stepped
end Patchelf.Research.TinyInterpreter
