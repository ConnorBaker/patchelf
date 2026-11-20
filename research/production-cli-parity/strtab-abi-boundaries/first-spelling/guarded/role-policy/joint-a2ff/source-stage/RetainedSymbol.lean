import ProgramWorlds
open Patchelf.Elf Patchelf.Elf.Adapter Patchelf.Elf.Layout
namespace FirstStage

def observedSymbols (v : ValidElfFile) := v.dynsym.map fun s => s.symbols.map symbolOfTyped

theorem symbol_rebase (v : ValidElfFile) (mode : Bool) (pool : StringSection) (grow : v.dynstr.size ≤ pool.size)
    (off : Fin pool.size) : observedSymbols (setPathInPool v mode pool grow off) = observedSymbols v := by
  unfold observedSymbols setPathInPool
  cases v.dynsym with
  | none => rfl
  | some symbols =>
    simp [SymbolSection.rebase,Array.map_map,Function.comp_def,symbolOfTyped]

theorem firstRetains (src : ByteArray) (e : ElfFile) (v : ValidElfFile) (mode : Bool) (path : ByteArray)
    (rows : Array DynEntry) (original : e.dynamic = some rows) (present : v.dynamic.isSome)
    (absent : rows.filter DynEntry.isRpathish = #[]) (pool : v.dynstr.size = 0 ∨ v.dynstr.toTable = nulPool)
    (nonempty : path.size ≠ 0) :
    let written := replacePathBytes src e v mode path present none
    observedSymbols written = observedSymbols v ∧ written.interp = v.interp ∧
      written.dynstr.bytes = (nulPool.bytes ++ path).push 0 := by
  intro written
  rcases pool with zero | one
  · unfold written replacePathBytes
    simp only [dif_pos zero]
    exact ⟨symbol_rebase ..,rfl,rfl⟩
  · obtain ⟨grow,width,action⟩ := singleton_action src e v mode path _ original absent present one nonempty
    dsimp only [written]; rw [action]
    exact ⟨symbol_rebase ..,rfl,rfl⟩

theorem toElf_symbols (e : ElfFile) (v : ValidElfFile) (ix sy : Nat)
    (ds : e.dynstrIdx = some ix) (kind : ∀ h : ix < e.sections.size, e.sections[ix].type = ShType.SHT_STRTAB)
    (selected : e.dynsymIdx = some sy) (values : Array Symbol)
    (available : observedSymbols v = some values) (noInterp : v.interp = none) :
    (toElfFile e v).contentAt (some sy) = some (.dynsym values) := by
  have target : (applyDynstr e v.dynstr).dynsymIdx = some sy := by
    unfold applyDynstr; rw [ds]
    exact (ElfFile.updateSectionContent_findUniqueTypeIdx e ix (.strtab v.dynstr.toTable) ShType.SHT_DYNSYM (fun hi => (kind hi).symm)).trans selected
  unfold toElfFile
  change (applyInterp _ v.interp).contentAt _ = _
  have no (a : ElfFile) : applyInterp a none = a := by unfold applyInterp applyOpt; cases a.interpIdx <;> rfl
  rw [noInterp,no]
  apply typeOpt (different := by simp only [SectionContent.type]; decide)
  apply typeOpt (different := by simp only [SectionContent.type]; decide)
  apply typeOpt (different := by simp only [SectionContent.type]; decide)
  apply typeOpt (different := by simp only [SectionContent.type]; decide)
  let a := applyDynsym (applyDynstr e v.dynstr) v.dynsym
  have content : a.contentAt (some sy) = some (.dynsym values) := by
    unfold observedSymbols at available
    obtain ⟨sym,at_,rfl⟩ := Option.map_eq_some_iff.mp available
    unfold a applyDynsym applyOpt; rw [target,at_]
    obtain ⟨bound,_⟩ := ElfFile.findUniqueTypeIdx_section_type _ _ _ target
    simp only [ElfFile.contentAt,Option.bind_some]
    rw [dif_pos (by simpa only [ElfFile.updateSectionContent_sections_size] using bound)]
    exact congrArg some (ElfFile.updateSectionContent_content_self _ _ _ _)
  change (applyDynamic a _).contentAt _ = _
  unfold applyDynamic
  cases at_ : a.dynamicIdx with
  | none => exact content
  | some j =>
    have ne := other a sy _ content ShType.SHT_DYNAMIC (by change ShType.SHT_DYNSYM ≠ ShType.SHT_DYNAMIC; decide) at_
    cases v.dynamic with
    | none => exact content
    | some d =>
      cases a.dynamic <;> rw [ElfFile.updateSectionContent_contentAt_some_ne _ _ _ _ ne] <;> exact content

end FirstStage
#print axioms FirstStage.firstRetains
#print axioms FirstStage.toElf_symbols
