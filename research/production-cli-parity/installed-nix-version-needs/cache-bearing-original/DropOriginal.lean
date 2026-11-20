import CacheDrop
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.CLI
namespace Patchelf.Elf.ResolutionCache.Phases
open Research.FreshPath Projection

def dropOriginal (src : ByteArray) (pe : ParsedElf) :
    Option ((a : Ready src pe.elf) × (next : ParsedElf) × PLift (
      flagDropResolutionCache.run (initialPathState src pe) =
        pure ((),⟨⟨emit src a.x.val,next,#[],none⟩,none,some (.common (kept a.after))⟩) ∧
      a.v.runtimeCacheNotes (emit src a.x.val) = .ok [] ∧
      a.v.noteMeanings (emit src a.x.val) = .ok a.after)) := do
  let a ← sourceReady src pe.elf
  let ⟨next,p⟩ ← typedRead src a.x.val a.valid a.enough
  if r : (pathProgramReads src pe.elf).isEmpty then
    return ⟨a,next,⟨a.drop p (Array.isEmpty_iff.mp r),a.realize.2.2⟩⟩
  none
end Patchelf.Elf.ResolutionCache.Phases
#print axioms Patchelf.Elf.ResolutionCache.Phases.dropOriginal
