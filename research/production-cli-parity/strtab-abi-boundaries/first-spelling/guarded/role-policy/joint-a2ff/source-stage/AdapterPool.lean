import Canonical
import Patchelf.Elf.OpToElfFactor
open Patchelf.Elf Patchelf.Elf.Adapter Patchelf.Elf.Layout
namespace FirstStage

theorem other (e : ElfFile) (i : Nat) (c : SectionContent) (sel : e.contentAt (some i) = some c)
    (ty : ShType) (distinct : c.type ≠ ty) {j} (found : e.findUniqueTypeIdx ty = some j) : i ≠ j := by
  rintro rfl
  obtain ⟨lt,kind⟩ := ElfFile.findUniqueTypeIdx_section_type e ty i found
  simp only [ElfFile.contentAt,Option.bind_some,dif_pos lt,Option.some.injEq] at sel
  exact distinct ((congrArg SectionContent.type sel).symm.trans kind)

theorem typeOpt (e : ElfFile) (i : Nat) (c : SectionContent) (ty : ShType) (val : Option α)
    (mk : α → SectionContent) (different : c.type ≠ ty) (keep : e.contentAt (some i) = some c) :
    (applyOpt e (e.findUniqueTypeIdx ty) val mk).contentAt (some i) = some c := by
  unfold applyOpt
  cases at_ : e.findUniqueTypeIdx ty with
  | none => exact keep
  | some j =>
    cases val with
    | none => exact keep
    | some a => rw [ElfFile.updateSectionContent_contentAt_some_ne _ _ _ _ (other e i c keep ty different at_)]; exact keep

private theorem dynamicOther (e : ElfFile) (i : Nat) (c : SectionContent) (val : Option (DynamicSection ds))
    (different : c.type ≠ ShType.SHT_DYNAMIC) (keep : e.contentAt (some i) = some c) :
    (applyDynamic e val).contentAt (some i) = some c := by
  unfold applyDynamic
  cases at_ : e.dynamicIdx with
  | none => exact keep
  | some j =>
    cases val with
    | none => exact keep
    | some d =>
      have ne := other e i c keep _ different at_
      cases e.dynamic <;> rw [ElfFile.updateSectionContent_contentAt_some_ne _ _ _ _ ne] <;> exact keep

theorem toElf_pool (e : ElfFile) (v : ValidElfFile) (i : Nat) (at_ : e.dynstrIdx = some i)
    (inside : i < e.sections.size) (noInterp : v.interp = none) :
    (toElfFile e v).contentAt (some i) = some (.strtab v.dynstr.toTable) := by
  unfold toElfFile
  change (applyInterp _ v.interp).contentAt _ = _
  rw [noInterp]
  have no (a : ElfFile) : applyInterp a none = a := by
    unfold applyInterp applyOpt; cases a.interpIdx <;> rfl
  rw [no]
  apply typeOpt (different := by simp only [SectionContent.type]; decide)
  apply typeOpt (different := by simp only [SectionContent.type]; decide)
  apply typeOpt (different := by simp only [SectionContent.type]; decide)
  apply typeOpt (different := by simp only [SectionContent.type]; decide)
  apply dynamicOther (different := by simp only [SectionContent.type]; decide)
  apply typeOpt (different := by simp only [SectionContent.type]; decide)
  unfold applyDynstr; rw [at_]
  simp only [ElfFile.contentAt,Option.bind_some]
  rw [dif_pos (by simpa only [ElfFile.updateSectionContent_sections_size] using inside)]
  exact congrArg some (ElfFile.updateSectionContent_content_self _ _ _ _)
end FirstStage
#print axioms FirstStage.toElf_pool
