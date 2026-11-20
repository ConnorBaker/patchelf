import PreparedOwner
import TypedGrown
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.Encoder VersionSupport
namespace Patchelf.Research.FreshPath
def Growth.reopenPrepared (g : Growth src text opts q) : Except String
    {pe : ParsedElf // parse (encodeBody g.placed) = .ok pe ∧
        ResolutionCache.cacheOwner (encodeBody g.placed) pe.elf = .ok none} := do
  let p ← placedHeader g.placed
  let ⟨absent⟩ ← preparedOwner src g.parsed.elf g.placed p
  let ⟨pe,same,read⟩ ← MovedParse.qualified g.placed
  return ⟨pe,read,same ▸ absent⟩
end Patchelf.Research.FreshPath
#print axioms Patchelf.Research.FreshPath.Growth.reopenPrepared
