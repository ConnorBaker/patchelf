import OldBody
open Patchelf.Elf Patchelf.Elf.Adapter
namespace Comparison
theorem elected (e : ElfFile) (h : e.dynamicIdx = some i) :
    ∃ xs, e.contentAt (some i) = some (.dynamic xs) := by
  obtain ⟨b,t⟩ := e.findUniqueTypeIdx_section_type Layout.ShType.SHT_DYNAMIC i h
  change (e.sections[i]'b).content.type = _ at t
  simp only [ElfFile.contentAt, Option.bind_some, dif_pos b]
  cases k : (e.sections[i]'b).content with
  | raw ty allowed bytes =>
    simp only [k, SectionContent.type] at t
    subst ty
    contradiction
  | dynamic xs => exact ⟨xs,rfl⟩
  | _ => simp only [k, SectionContent.type] at t; exact False.elim ((by decide : ¬ _ = Layout.ShType.SHT_DYNAMIC) t)

theorem exactAdapter (e : ElfFile) {ds : StringSection} (d : Option (DynamicSection ds)) :
    previous e d = applyDynamic e d := by
  cases idx : e.dynamicIdx with
  | none => cases d <;> simp [previous,applyDynamic,idx]
  | some i =>
    obtain ⟨xs,content⟩ := elected e idx
    cases d <;> simp [previous,applyDynamic,ElfFile.dynamic,idx,content]
theorem exactTemplate (e : ElfFile) (target : ValidElfFile) :
    previousToElfFile e target = toElfFile e target := by
  simp only [previousToElfFile,toElfFile,exactAdapter]
end Comparison
#print axioms Comparison.exactAdapter
#print axioms Comparison.exactTemplate
