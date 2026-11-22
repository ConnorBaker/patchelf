import WordImage
open Patchelf Elf ClassView StoredNeeded OriginalComparison.ModeImage
namespace NeededWord

structure Reopen (src : ByteArray) (ws : Words) where
  before : ParsedElf
  after : ParsedElf
  opened : parse src = .ok before
  reopened : parse (emit src ws) = .ok after
  validated : validateBytes (emit src ws) = .ok ()
  owners : FileTrailer.ownership (emit src ws) after.elf = FileTrailer.ownership src before.elf

private def need (p : Prop) [Decidable p] (label : String) : Except String (PLift p) :=
  if hp : p then .ok ⟨hp⟩ else .error label

private def present (a : Option α) (label : String) : Except String {x // a = some x} :=
  match a with
  | some x => .ok ⟨x,rfl⟩
  | none => .error label

private def good (a : Except ε α) : Except String {x // a = .ok x} :=
  match a with
  | .ok x => .ok ⟨x,rfl⟩
  | .error _ => .error "original header"

private def dynamic (c : SectionContent) : Except String {xs // c=.dynamic xs} :=
  match c with
  | .dynamic xs => pure ⟨xs,rfl⟩
  | _ => throw "projected section type"

deriving instance DecidableEq for DynEntry

private instance (src : ByteArray) (ws : Words) (h : ElfHeader) : Decidable (Resource src ws h) := by unfold Resource; infer_instance

def qualify (src : ByteArray) (ws : Words) (x y : UInt64) : Except String (Reopen src ws) := do
  let ⟨h,hh⟩ ← good (Parse.parseHeader src)
  let e := original src h
  let ⟨i,idx⟩ ← present e.dynamicIdx "no DYNAMIC"
  let ⟨es,dyn⟩ ← present e.dynamic "no dynamic entries"
  let ⟨ds,pool⟩ ← present e.dynstr "no named dynstr"
  let ⟨hi⟩ ← need (i<(rows src h).size) "DYNAMIC index"
  have inside : i<e.sections.size := by simpa only [e,original,sectionsFromShdrs,Array.size_map] using hi
  have content : e.sections[i].content = .dynamic es := by
    unfold ElfFile.dynamic at dyn
    simp only [idx,ElfFile.contentAt,Option.bind_some,dif_pos inside] at dyn
    split at dyn <;> simp_all
  let ⟨ld⟩ ← need e.IsLoadable "original typed layout"
  let ⟨coverage⟩ ← need e.sectionFileInSomePtLoad "original LOAD"
  let ⟨bound⟩ ← need (y.toNat<ds.bytes.size) "new index exceeds named dynstr"
  let ⟨pair,declared⟩ ← good (declaredSectionSupport src e)
  let ⟨disjoint⟩ ← need (pair=(true,true)) "original declared overlaps"
  have support := declared.trans (congrArg Except.ok disjoint)
  let ⟨head⟩ ← need (Licensed src ws [⟨0,64⟩]) "ELF header"
  let ⟨ph⟩ ← need (∀ k : Fin h.phnum.toNat, Licensed src ws [pcell h k]) "program headers"
  let ⟨sh⟩ ← need (∀ k : Fin h.shnum.toNat, Licensed src ws [scell h k]) "section headers"
  let frames : Frames src ws h := ⟨head,ph,sh⟩
  let ⟨areas⟩ ← need (Resource src ws h) "section reads"
  let ⟨other⟩ ← need (∀ j : Fin (rows src h).size, j.val≠i → kept src ws (rows src h)[j.val]) "another section changes"
  let newRows := es.map (replace x y)
  let ⟨projected,hit⟩ ← dynamic (patchSection src ws (rows src h)[i]).content
  let ⟨same⟩ ← need (projected=newRows) "section differs from requested word replacement"
  have lic : Licensed src ws [] := ⟨head.1,by simp⟩
  have modeled := model_update lic areas hi other (hit.trans (congrArg SectionContent.dynamic same))
  let out := e.updateSectionContent i (.dynamic newRows)
  have v : out.IsValid := valid ld.toIsValid idx inside content dyn pool bound
  have lay : e.DynamicLayout out := .of_cases (.inr ⟨i,inside,es,replace x y,content,rfl⟩)
  have first : parseImage src = Except.ok e := by unfold parseImage; rw [hh]; rfl
  have next := (image lic frames areas hh).trans (congrArg Except.ok modeled)
  have parsed := parse_typed next v
  have tab := frames.tables.2.2
  return ⟨⟨e,ld.toIsValid⟩,⟨out,v⟩,parse_typed first ld.toIsValid,parsed,
    validate_typed parsed lay.header lay.programs emit_size tab support (lay.loadable pool v ld)
      (covered coverage inside content (replace x y)),
    owner_eq lay.header lay.programs tab⟩

end NeededWord
