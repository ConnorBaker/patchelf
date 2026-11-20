import ObjectElection
import OriginalOwner
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.Elf.NeededReplacement Patchelf.Elf.ClassView.NeededRoleRows
namespace VersionWord.Joint

def projectObjects (src : ByteArray) (ws : Words) (owner : Owner src) :
    Except String (PLift (
      objectLocations owner.source.view (emit src ws) = .ok owner.source.objects ∧
      objectValues owner.source.view (emit src ws) owner.source.layers owner.source.objects = .ok owner.source.objectData)) := do
  let s := owner.source
  let ⟨tables⟩ ← needProof (∀ t ∈ s.view.sections.zipIdx.toList, SymbolCellsCovered s.view src ws t)
    "a spelling would change an observed object declaration"
  let ⟨covered⟩ ← needProof (spellingObjectsCovered src s ws = true)
    "a spelling would change an observed object payload or has unsupported backing"
  return ⟨(objectLocations_emitted s.view src ws tables).trans (elected_source owner.elected).2.2.1,
    (covered_data covered s.view).trans (elected_source owner.elected).2.2.2⟩
end VersionWord.Joint
