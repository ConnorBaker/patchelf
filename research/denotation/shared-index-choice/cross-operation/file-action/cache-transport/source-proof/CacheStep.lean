import BareStep
open Patchelf Elf ClassView CLI
namespace EnrolledFile
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
private theorem leftIO (x : α) (k : α → IO β) : (pure x >>= k : IO β) = k x := rfl
private theorem getRun (k : FlagFileState → FlagRun α) (s : FlagFileState) :
    (get >>= k).run s = (k s).run s := rfl

theorem notedStep (src out : ByteArray) (pe po : ParsedElf) (changed : out ≠ src)
    (noPrograms : pathProgramReads src pe.elf = #[]) (parseOut : parse out = .ok po) (notes : ClassView.NoteFrame) :
    (flagStep (.ok (.bytes out)) .replaceNeeded).run ⟨ProgramEditSource.ofInput src pe,none,some notes⟩ =
      pure ((),⟨⟨out,po,#[],none⟩,none,some notes⟩) := by
  have step := storedStep src out pe po changed noPrograms parseOut
  have ne : (out==src)=false := by simpa using changed
  unfold flagStep
  simp only [StateT.run_bind]
  rw [StateT.run_pure,leftIO,StateT.run_get,leftIO]
  simp only [Option.isNone_none,Bool.and_true]
  have old : (ProgramEditSource.ofInput src pe).bytes=src := rfl
  simp only [old,ne,Bool.false_eq_true,if_false,StateT.run_bind,StateT.run_pure,leftIO]
  have mode : (OldSections.Edit.replaceNeeded==OldSections.Edit.path)=false := rfl
  rw [mode,step]
  rfl
end EnrolledFile
