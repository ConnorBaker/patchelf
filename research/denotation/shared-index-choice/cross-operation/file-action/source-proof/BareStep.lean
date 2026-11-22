import BarePublication
open Patchelf Elf ClassView CLI
namespace EnrolledFile
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
private theorem leftIO (x : α) (k : α → IO β) : (pure x >>= k : IO β) = k x := rfl
private theorem getRun (k : FlagFileState → FlagRun α) (s : FlagFileState) :
    (get >>= k).run s = (k s).run s := rfl

theorem unchangedCache (s : FlagFileState) (none_ : ResolutionCache.cacheOwner s.bytes s.parsed.elf=.ok none) :
    flagDropResolutionCache.run s = pure ((),s) := by
  have raw : ResolutionCache.removeWithProgramMap s.bytes s.parsed.elf = .ok (s.bytes,pure) := by
    simp only [ResolutionCache.removeWithProgramMap,none_,Bind.bind,Except.bind,pure,Except.pure]
  have ready : ResolutionCache.prepareEdit s.bytes s.parsed.elf = .ok (s.bytes,pure,none) := by
    simp [ResolutionCache.prepareEdit,raw]
    rfl
  unfold flagDropResolutionCache
  rw [getRun]
  simp only [ready,StateT.run_bind]
  change (flagStep (.ok (.bytes s.bytes)) .other (some pure)).run s = _
  unfold flagStep
  simp only [StateT.run_bind]
  simp only [StateT.run_pure,StateT.run_get,leftIO,beq_self_eq_true,Option.isNone_none,Bool.and_self,if_true]

attribute [local irreducible] parse pathProgramReads poolView retainRuntimeRelocations

theorem storedStep (src out : ByteArray) (pe po : ParsedElf) (changed : out ≠ src)
    (noPrograms : pathProgramReads src pe.elf = #[]) (parseOut : parse out = .ok po) :
    (ProgramEditSource.ofInput src pe).step out = .ok ⟨out,po,#[],none⟩ := by
  have original : ProgramEditSource.ofInput src pe = ⟨src,pe,#[],none⟩ := by
    simp only [ProgramEditSource.ofInput,noPrograms]
  rw [original]
  have ne : (out==src)=false := by simpa using changed
  have parsed : (parse out).mapError CliError.parseFailed = .ok po := by rw [parseOut]; rfl
  have empty (u : Bool) : restorePathProgramReadsIn #[] po.elf out u ".dynstr" = .ok out := rfl
  conv => lhs; unfold ProgramEditSource.step; rw [ne]; whnf; arg 2; rw [parsed]
  change (do
    let bytes ← (restorePathProgramReadsIn #[] po.elf out _ ".dynstr").mapError CliError.opPreconditionFailed
    let newParsed ← if bytes == out then pure po else (parse bytes).mapError CliError.parseFailed
    pure (⟨bytes,newParsed,#[],none⟩ : ProgramEditSource)) = _
  rw [empty]
  simp only [Except.mapError,Bind.bind,Except.bind,beq_self_eq_true,if_true]
  rfl

theorem stepRun (src out : ByteArray) (pe po : ParsedElf) (changed : out ≠ src)
    (noPrograms : pathProgramReads src pe.elf = #[]) (parseOut : parse out = .ok po) :
    (flagStep (.ok (.bytes out)) .replaceNeeded).run ⟨ProgramEditSource.ofInput src pe,none,none⟩ =
      pure ((),⟨⟨out,po,#[],none⟩,none,none⟩) := by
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
