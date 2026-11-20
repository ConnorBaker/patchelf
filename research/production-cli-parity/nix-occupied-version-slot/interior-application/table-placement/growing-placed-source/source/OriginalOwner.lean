import GrowthVersionWindow
import OriginalSection
import PlacedPayload
open Patchelf.Elf Patchelf.Research.TablePlacement
namespace FixedOrigin.Relocations.Independent
open FixedOrigin.Version
local instance (c : SectionContent) : Decidable (Stable c) := by
  cases c <;> dsimp [Stable] <;> infer_instance

def originalContent (h : GrowRows.Source src e text)
    (r : TableResources page e (h.edited false)) (i : Nat) : Except String
    (PLift (∃ he : i < e.sections.size, ∃ hp : i < r.placed.sections.size,
      (r.placed.sections[i]'hp).content = (e.sections[i]'he).content)) := do
  let ⟨he⟩ ← ensure (i < e.sections.size) "original owner index"
  let ⟨hp⟩ ← ensure (i < r.placed.sections.size) "placed owner index"
  let ⟨hs⟩ ← ensure (i < (h.edited false).sections.size) "edited owner index"
  let ⟨notPool⟩ ← ensure (e.dynstrIdx ≠ some i) "relocation owner is edited pool"
  let ⟨same⟩ ← FixedOrigin.AdapterContent.CoreContent h i
  have content : ((h.edited false).sections[i]'hs).content = (e.sections[i]'he).content := by
    simp only [if_neg notPool,ElfFile.contentAt,Option.bind_some,dif_pos hs,dif_pos he] at same
    exact Option.some.inj same
  let ⟨safe⟩ ← ensure (Stable (e.sections[i]'he).content) "edited structured owner"
  return ⟨he,hp,(placed_content r i hs hp (content.symm ▸ safe)).trans content⟩
end FixedOrigin.Relocations.Independent
#print axioms FixedOrigin.Relocations.Independent.originalContent
