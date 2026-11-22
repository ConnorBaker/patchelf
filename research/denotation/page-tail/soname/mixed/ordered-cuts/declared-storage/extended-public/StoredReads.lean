import ActivePrefix
import ValidityReads
import ImageTyped
open Patchelf Elf Encoder Writer ClassView MappedPathSet PoolSource I386Image StoredNeeded
namespace DynamicStorage

/-- The declaration may extend past the last active entry. Only serialized active
    row bytes and independently elected structural reads constrain typed validity. -/
def structural (m : Moved.Image src) (h : ElfHeader) (t : ElfFile) (v : t.IsValid) :
    E (PLift ((CleanTyped.image m.file h).IsValid)) := do
  let e := CleanTyped.image m.file h
  let sh := CleanTyped.rows m.file h
  let ⟨ds,elected⟩ ← stored t.dynamic
  let ⟨d,idx⟩ ← stored t.dynamicIdx
  let ⟨hd⟩ ← demand (d<t.sections.size) "typed dynamic section index"
  let ⟨shape⟩ ← demand (e.sections.size=t.sections.size ∧ e.header.shstrndx=t.header.shstrndx ∧ e.headerCountsConsistent)
    "stored header or section count changed"
  let ⟨other⟩ ← demand (∀ i : Fin e.sections.size, i.val≠d → StructuralReads.row e.sections[i.val]=
    StructuralReads.row (t.sections[i.val]'(shape.1 ▸ i.isLt))) "unrelated structural section changed"
  let ⟨ins⟩ ← demand (d<sh.size) "stored dynamic section index"
  let r := sh[d]
  let data := m.file.window ⟨r.offset.val,r.size.val⟩
  let ⟨row⟩ ← demand (r.name=t.sections[d].name ∧ r.type=Layout.ShType.SHT_DYNAMIC ∧
    ds.size≤r.size.val/16 ∧ data.extract 0 (ds.size*16)=writeArray DynEntry.write ds)
    "stored dynamic header or active row bytes differ"
  have old : t.sections[d].content=SectionContent.dynamic ds := by
    obtain ⟨j,jx,_,cell⟩ := t.dynamic_eq_some_elim ds elected
    cases Option.some.inj (jx.symm.trans idx)
    exact cell
  have active := v.dynamic_wf.1 ds elected
  have dyn := activePrefix data ds (r.size.val/16) row.2.2.1 row.2.2.2 active.choose active.choose_spec.1 active.choose_spec.2
  have here : d<e.sections.size := shape.1.symm ▸ hd
  have projected : e.sections[d].content=SectionContent.dynamic ds := by
    simp only [e,CleanTyped.image,Array.getElem_map]
    change decodeSectionContent (if r.type=Layout.ShType.SHT_NOBITS then {} else data) {r with offset:=⟨0⟩}=_
    simp only [decodeSectionContent,row.2.1]
    exact congrArg SectionContent.dynamic dyn
  have readName : e.sections[d].name=r.name := by simp only [e,CleanTyped.image,Array.getElem_map];rfl
  return ⟨StructuralReads.valid t e v shape.2.2 (by
    apply Array.ext
    · simpa only [Array.size_map] using shape.1
    · intro j hj ht
      simp only [Array.getElem_map]
      by_cases atD : j=d
      · subst j; exact Prod.ext (readName.trans row.1) (congrArg StructuralReads.content (projected.trans old.symm))
      · exact other ⟨j,by simpa using hj⟩ atD) shape.2.1⟩
end DynamicStorage
#print axioms DynamicStorage.structural
