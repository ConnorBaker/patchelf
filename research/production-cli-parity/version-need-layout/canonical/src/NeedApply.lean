import NeedLayout
import Patchelf.Elf.Adapter
namespace Patchelf.Research.NeedCanonical
open Elf
/-- Feed a linked canonical realization to the existing optional-section adapter. -/
def applyNeeds (e : ElfFile) (rows : Array Verneed) : ElfFile :=
  Adapter.applyVerneed e (some ⟨layout rows⟩)
end Patchelf.Research.NeedCanonical
