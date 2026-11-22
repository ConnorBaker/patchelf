import PriorBodies
namespace Patchelf.Elf.NeededReplacement
open ClassView StoredNeeded
theorem sameSpelling (b old raw : ByteArray) (s : MappedRequirements.Source) :
    spellingMaterials b old raw s = priorSpellingMaterials b old raw s := by
  unfold spellingMaterials priorSpellingMaterials
  simp only [DefinitionArea.checkRole,MappedPathSet.versionNameSpan,bind_assoc,pure_bind]
  rfl
end Patchelf.Elf.NeededReplacement
