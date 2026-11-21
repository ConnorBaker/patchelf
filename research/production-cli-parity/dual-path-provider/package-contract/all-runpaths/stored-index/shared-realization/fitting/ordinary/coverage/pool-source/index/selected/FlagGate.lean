import Remaining
import TargetSupport

open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded I386Image
namespace Staged

/-- At the ordinary forced pool-move caller on the parsed original, the first
remaining action is cleanup of the certified raw image. -/
def atFlags (src raw : ByteArray) : E {out : ByteArray // ∃ pe source,
    parse src=.ok pe ∧ pathNameSource src=.ok (some source) ∧
    CLI.moveOrdinaryPool src pe.elf raw=remaining src pe.elf raw source out} := do
  match parse src with
  | .error err => throw (ValidateFailure.parseFailed err).message
  | .ok pe =>
    let ⟨cache⟩ ← demand ((ResolutionCache.cacheOwner src pe.elf).toOption == some none)
      "source cache present or unreadable"
    let ⟨arch⟩ ← demand (pe.elf.header.machine == 183) "unsupported machine"
    match valid : (validateImageSections src pe.elf).mapError (·.message) with
    | .error msg => throw msg
    | .ok _ =>
      let ⟨out,h⟩ ← toCleanup src raw
      return ⟨out,by
        obtain ⟨source,target,old,enabled,moved,fresh,accepted⟩ := h
        refine ⟨pe,source,rfl,old,?_⟩
        unfold CLI.moveOrdinaryPool
        simp [cache,arch,valid,old,enabled,moved,fresh,accepted,ClassView.need,
          bind,Except.bind,pure,Except.pure,remaining]⟩
end Staged
