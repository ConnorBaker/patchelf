import PublicBytes
open Patchelf Elf CLI ClassView MappedPathSet StoredNeeded
namespace RoleAppend

theorem ioLeft (x : α) (k : α → IO β) : (pure x >>= k) = k x := rfl

def start (b : ByteArray) (pe : ParsedElf) : FlagFileState := ⟨ProgramEditSource.ofInput b pe,none,none⟩

theorem drop (src : ByteArray) (pe : ParsedElf) (free : ResolutionCache.cacheOwner src pe.elf=.ok none) :
    flagDropResolutionCache.run (start src pe) = pure ((),start src pe) := by
  have no : ResolutionCache.prepareEdit src pe.elf=.ok (src,pure,none) := by
    simp [ResolutionCache.prepareEdit,ResolutionCache.removeWithProgramMap,free,bind,Except.bind,pure,Except.pure]
  simp only [flagDropResolutionCache,StateT.run_bind,StateT.run_get,ioLeft]
  change (do
    let answer ← StateT.run (monadLift (m:=IO) (n:=FlagRun) (IO.ofExcept (ResolutionCache.prepareEdit src pe.elf))) (start src pe)
    let (⟨out,indices,frame⟩,st) := answer
    let result := match frame with | some retained => RunResult.cacheEdited out retained | none => .bytes out
    (flagStep (.ok result) .other (some indices)).run st) = _
  rw [no]
  change (flagStep (.ok (.bytes src)) .other (some pure)).run (start src pe) = _
  unfold flagStep
  simp [StateT.run_bind,StateT.run_get,ioLeft,start,ProgramEditSource.ofInput]

theorem refused (src : ByteArray) (pe : ParsedElf) (opts : Options) (path : ByteArray) (why : CliError)
    (pool : requirePathPool src pe.elf=.error why)
    (existing : (pe.elf.dynstr.any (·.bytes.isEmpty) ||
      (pe.elf.dynamic.getD #[]).any (fun row => row.tag == .strsz && row.value == 0))=false) :
    flagPathResult opts (start src pe) path = .error why := by
  have many : replaceMultiplePathsBytes opts src pe.elf path=.error why := by
    simp [replaceMultiplePathsBytes,pool,bind,Except.bind]
  have one : replacePathRowsBytes opts src pe.elf path=.error why := by
    simp only [replacePathRowsBytes,existing,Bool.false_eq_true,if_false,pool];rfl
  unfold flagPathResult
  change (do
    pure PUnit.unit
    if _ then replaceMultiplePathsBytes opts src pe.elf path
         else replacePathRowsBytes opts src pe.elf path)=_
  simp [many,one,pure,Except.pure,bind,Except.bind]
end RoleAppend
