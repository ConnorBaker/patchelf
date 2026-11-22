import SplitBody
open Patchelf Elf CLI
namespace BareRunpath

attribute [local irreducible] flagStep flagDropResolutionCache ProgramEditSource.step OldSections.retain parse
  ResolutionCache.prepareEdit ResolutionCache.removeWithProgramMap

private theorem left (x : α) (k : α → IO β) : (pure x >>= k : IO β) = k x := rfl

private theorem step (s : FlagFileState) (m : Nat → Except String Nat)
    :
    (flagStep (.ok (.bytes s.bytes)) .other (some m)).run s = (pure ((),s) : IO _) := by
  unfold flagStep
  simp [left]

theorem cacheIdle (s : FlagFileState)
    (absent : ResolutionCache.cacheOwner s.bytes s.parsed.elf=.ok none) :
    flagDropResolutionCache.run s = (pure ((),s) : IO _) := by
  have same : (s.bytes == s.bytes)=true := by cases s.bytes with | mk data => change (data == data)=true; simp
  have removed : ResolutionCache.removeWithProgramMap s.bytes s.parsed.elf = .ok (s.bytes,pure) := by
    unfold ResolutionCache.removeWithProgramMap; rw [absent]; rfl
  have ready : ResolutionCache.prepareEdit s.bytes s.parsed.elf = .ok (s.bytes,pure,none) := by
    simp only [ResolutionCache.prepareEdit,removed,same,if_true]; rfl
  unfold flagDropResolutionCache
  simp [ready,IO.ofExcept,left,step s]
end BareRunpath
