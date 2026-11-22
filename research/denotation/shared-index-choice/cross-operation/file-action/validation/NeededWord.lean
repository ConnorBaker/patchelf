import DynamicValidity
import Patchelf.Elf.Encoder
open Patchelf Elf
namespace NeededWord

def replace (old new : UInt64) (d : DynEntry) : DynEntry :=
  if d.tag = .needed ∧ d.value = old then { d with value := new } else d

@[simp] theorem replace_tag : (replace x y d).tag = d.tag := by unfold replace; split <;> rfl

theorem valid {e : ElfFile} {y : UInt64} (ok : e.IsValid) (owner : e.dynamicIdx = some i) (bound : i < e.sections.size)
    (content : e.sections[i].content = .dynamic es) (read : e.dynamic = some es)
    (pool : e.dynstr = some ds) (fits : y.toNat < ds.bytes.size) :
    (e.updateSectionContent i (.dynamic (es.map (replace x y)))).IsValid := by
  apply CutValidity.dynamic_valid e i es _ ok bound content owner
  · obtain ⟨size, last, only⟩ := ok.dynamic_wf.1 es read
    simpa only [CutValidity.Terminal, Array.size_map, Array.getElem_map, replace_tag] using
      (show CutValidity.Terminal es from ⟨size,last,only⟩)
  · intro actual selected
    have eq := Option.some.inj (selected.symm.trans pool)
    subst actual
    intro j hj ref
    rw [Array.size_map] at hj
    have same := ok.dynamic_wf.2 es ds read pool j hj
    simp only [Array.getElem_map,DynEntry.isStringRef,replace_tag] at ref
    simp only [Array.getElem_map,replace]
    split <;> first | exact fits | exact same ref

theorem covered {e : ElfFile} (old : e.sectionFileInSomePtLoad) (bound : i < e.sections.size)
    (content : e.sections[i].content = .dynamic es) (f : DynEntry → DynEntry) :
    (e.updateSectionContent i (.dynamic (es.map f))).sectionFileInSomePtLoad := by
  let t := e.updateSectionContent i (.dynamic (es.map f))
  have geom : e.DynamicLayout t := .of_cases (.inr ⟨i,bound,es,f,content,rfl⟩)
  intro j hj
  have h := geom.count ▸ hj
  have row := geom.row j hj h
  have flags : (t.sections[j]'hj).flags = e.sections[j].flags := by
    by_cases eq : j=i
    · subst j; rw [show t.sections[i]=_ from e.updateSectionContent_getElem_self _ _ bound hj]
    · rw [show t.sections[j]=_ from e.updateSectionContent_getElem_ne _ _ _ h eq hj]
  change t.sectionInSomePtLoad j hj
  simpa only [ElfFile.sectionInSomePtLoad,row.kind,row.offset,row.encoded,flags,geom.programs] using (old j h)
end NeededWord
