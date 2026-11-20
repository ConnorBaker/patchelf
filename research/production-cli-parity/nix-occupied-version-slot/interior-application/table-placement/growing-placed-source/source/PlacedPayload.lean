import MaskedContent
open Patchelf.Elf Patchelf.Research.TablePlacement
namespace FixedOrigin.Relocations.Independent
set_option maxHeartbeats 800000

def Stable (c : SectionContent) : Prop :=
  match c with
  | .dynamic _ | .dynsym _ => False
  | .raw ty _ _ => ty ≠ Layout.ShType.SHT_SYMTAB
  | _ => True

theorem stable_not_dynamic {c : SectionContent} (h : Stable c) : ∀ d, c ≠ .dynamic d := by
  cases c <;> simp_all [Stable]

theorem repair_content (before after : ElfFile) (s : Section) (h : Stable s.content) :
    (RelocateSymbols.repairSection before after s).content = s.content := by
  unfold RelocateSymbols.repairSection
  cases hc : s.content <;> simp_all [Stable]

theorem placed_content (r : TableResources page e edited) (i : Nat)
    (hi : i < edited.sections.size) (ho : i < r.placed.sections.size)
    (safe : Stable (edited.sections[i]'hi).content) :
    (r.placed.sections[i]'ho).content = (edited.sections[i]'hi).content := by
  let grown := r.bounds.grown page edited
  have count : grown.sections.size = edited.sections.size := by
    exact (masked_size page _ _ true).trans (syncDtStrszInFile_sections_size edited)
  have hg : i < grown.sections.size := count.symm ▸ hi
  have hs : i < (syncDtStrszInFile edited).sections.size := by simpa using hi
  have cg : (grown.sections[i]'hg).content = (edited.sections[i]'hi).content := by
    exact (masked_content page _ _ true i hg hs).trans
      (syncDtStrszInFile_sections_content_of_not_dynamic edited i hs hi (stable_not_dynamic safe))
  let backed := {grown with
    header := {grown.header with phoff := e.header.phoff}
    phdrs := (r.bounds.rows page edited).map (r.bounds.target page edited)}
  let synced := syncDtAddrTagsInFile backed (placedAddress e backed)
  have layout := custom_layout backed (placedAddress e backed)
  have hb : i < backed.sections.size := hg
  have hy : i < synced.sections.size := layout.count.symm ▸ hb
  have cy : (synced.sections[i]'hy).content = (edited.sections[i]'hi).content := by
    exact ((layout.row i hy hb).other (by
      change ∀ d, (grown.sections[i]'hg).content ≠ .dynamic d
      rw [cg]
      exact stable_not_dynamic safe)).trans cg
  change ((RelocateSymbols.apply (syncDtStrszInFile edited) synced).sections[i]'ho).content = _
  simp only [RelocateSymbols.apply, Array.getElem_map]
  exact (repair_content _ _ _ (cy ▸ safe)).trans cy
end FixedOrigin.Relocations.Independent
#print axioms FixedOrigin.Relocations.Independent.placed_content
