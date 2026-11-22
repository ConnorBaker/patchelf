import Patchelf.CLI.Flags

open Patchelf.Elf
namespace Patchelf.CLI

theorem prepare_from_owner (input : ByteArray) (e : ElfFile)
    (owner : {r // r = ResolutionCache.cacheOwner input e}) :
    ResolutionCache.prepareEdit input e owner = ResolutionCache.prepareEdit input e := by
  obtain ⟨_,rfl⟩ := owner
  rfl

theorem drop_from_owner (st : FlagFileState)
    (owner : {r // r = ResolutionCache.cacheOwner st.bytes st.parsed.elf}) :
    flagDropResolutionCacheFrom st owner = flagDropResolutionCacheFrom st := by
  obtain ⟨_,rfl⟩ := owner
  rfl

end Patchelf.CLI
