import AdapterRows
open Patchelf.Elf Patchelf.Elf.Adapter Patchelf.Elf.Layout
namespace FirstStage

theorem sections (src : ByteArray) (e : ElfFile) (v : ValidElfFile) (mode : Bool) (path : ByteArray)
    (xs : List DynEntry) (tags : ∀ d ∈ xs, passive d.tag) (z : UInt64)
    (original : e.dynamic = some (xs.toArray.push ⟨.null,z⟩)) (present : v.dynamic.isSome)
    (absent : ((xs.toArray.push ⟨.null,z⟩).filter DynEntry.isRpathish) = #[])
    (initial : v.dynamic = some (DynamicSection.empty v.dynstr))
    (pool : v.dynstr.size = 0 ∨ v.dynstr.toTable = nulPool)
    (nonempty : path.size ≠ 0) (raw : StringTable.NoNullBytes path)
    (ix : Nat) (selected : e.dynstrIdx = some ix) (fit : ix < e.sections.size)
    (kind : e.sections[ix].type = ShType.SHT_STRTAB) (noInterp : v.interp = none) :
    let edit := toElfFile e (replacePathBytes src e v mode path present none)
    ∃ j spelling, e.dynamicIdx = some j ∧ edit.contentAt (some ix) = some (.strtab spelling) ∧
      spelling.lookup 1 = some path ∧ edit.contentAt (some j) =
        some (.dynamic ((xs.toArray.push ⟨if mode then .rpath else .runpath,1⟩).push ⟨.null,z⟩)) := by
  intro edit
  let written := replacePathBytes src e v mode path present none
  have retained : written.interp = none := by
    rcases pool with zero | one
    · unfold written replacePathBytes
      simp only [dif_pos zero]
      exact noInterp
    · obtain ⟨grow,width,action⟩ := singleton_action src e v mode path _ original absent present one nonempty
      dsimp only [written]; rw [action]; exact noInterp
  obtain ⟨read,d,has,wire⟩ := first_action src e v mode path xs tags z original present absent initial pool nonempty raw
  obtain ⟨j,at_,hj,content⟩ := ElfFile.dynamic_eq_some_elim e _ original
  have origin : DynamicOrigin e j (xs.toArray.push ⟨.null,z⟩) :=
    ⟨at_,by simp [ElfFile.contentAt,hj,content]⟩
  refine ⟨j,written.dynstr.toTable,at_,toElf_pool e written ix selected fit retained,read,?_⟩
  rw [←wire]
  apply toElf_rows e written j _ d has origin _ retained
  intro i which h
  rw [selected] at which; cases which
  exact kind
end FirstStage
#print axioms FirstStage.sections
