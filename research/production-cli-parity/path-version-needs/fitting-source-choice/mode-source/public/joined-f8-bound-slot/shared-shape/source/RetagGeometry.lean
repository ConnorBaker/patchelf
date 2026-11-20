import RetagValid
import ShapeUpdate
open Patchelf.Elf Patchelf.Elf.Layout Patchelf.CLI
namespace OriginalComparison.ModeValidity
set_option maxHeartbeats 500000

abbrev replace (e : ElfFile) (i : Nat) (dyn : Array DynEntry) (f : DynEntry → DynEntry) :=
  e.updateSectionContent i (.dynamic (dyn.map f))

structure Selected (e : ElfFile) (i : Nat) (dyn : Array DynEntry) : Prop where
  bound : i < e.sections.size
  content : (e.sections[i]'bound).content = .dynamic dyn
  header : i ≠ e.header.shstrndx.toNat

def Selected.update (s : Selected e i dyn) (f : DynEntry → DynEntry) :
    ShapeUpdate e i (.dynamic (dyn.map f)) :=
  ⟨fun _ => by simp [Section.type,SectionContent.type,s.content],
   fun _ => by simp [Section.encodedSize,s.content], s.header⟩

theorem Selected.shape (s : Selected e i dyn) (f : DynEntry → DynEntry) (k : Nat)
    (hb : k < e.sections.size) (ht : k < (replace e i dyn f).sections.size) :
    let n := (replace e i dyn f).sections[k]'ht
    let o := e.sections[k]'hb
    n.type = o.type ∧ n.offset = o.offset ∧ n.encodedSize = o.encodedSize ∧ n.flags = o.flags :=
  (s.update f).shape k hb ht

theorem Selected.layout (s : Selected e i dyn) (f : DynEntry → DynEntry)
    (valid : layoutAlreadyValid e = true) : layoutAlreadyValid (replace e i dyn f) = true :=
  (s.update f).layout valid

theorem Selected.programs (s : Selected e i dyn) (f : DynEntry → DynEntry)
    (it : e.ptInterpAgreement) (dt : e.ptDynamicAgreement) :
    (replace e i dyn f).ptInterpAgreement ∧ (replace e i dyn f).ptDynamicAgreement :=
  (s.update f).programs it dt

theorem Selected.cover (s : Selected e i dyn) (f : DynEntry → DynEntry)
    (orig : e.sectionFileInSomePtLoad) : (replace e i dyn f).sectionFileInSomePtLoad :=
  (s.update f).cover orig

end OriginalComparison.ModeValidity
