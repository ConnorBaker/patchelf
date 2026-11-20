module
public import Patchelf.CLI
public import Patchelf.Elf.ByteRoundtrip
import all Patchelf.Elf.ByteRoundtrip
@[expose] public section
open Patchelf Patchelf.Elf Patchelf.CLI
namespace VersionSupport.MovedPool

/-- The two possible tables in the real editor's compact/shared placement choice. -/
def planned (page : Option Nat) (src : ByteArray) (before edited : ElfFile) (shared : Bool) : ElfFile :=
  let grown := (PoolGrowth.extend? before edited).getD edited
  let placed := (coverDynamicGrowth? src before grown).getD grown
  prepLayoutForEncodeWith page (syncDtStrszInFile placed) (lostMappings before placed)
    (fun target => syncDtAddrTagsInFile target (placedAddress before target)) shared

theorem placed_bytes (page : Option Nat) (src : ByteArray) (before edited : ElfFile) :
    ∃ shared, encodeEditWith page before edited (some src) = encodeBody (planned page src before edited shared) := by
  unfold encodeEditWith encodeWithTable planned
  dsimp only [Option.bind_some]
  split
  · exact ⟨false,rfl⟩
  · simp only [Id.run,bind,pure]
    split <;> first | exact ⟨false,rfl⟩ | (split <;> first | exact ⟨false,rfl⟩ | exact ⟨true,rfl⟩)

end VersionSupport.MovedPool
