import SectionSymbolNames
import GrowthReadLaws
namespace ElfDenotation.TracedSymbolNames
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles NameOnly.RuntimeCore
open SectionVersions SymbolObservation

def header (size : Nat) : GrowRead (ByteOrder × HeaderValues .elf64) := do
  let format ← readFormat
  GrowRead.require (format.cls == .elf64) "runtime roles require ELF64"
  let h ← readHeader ⟨.elf64,format.order⟩
  GrowRead.require (headerProfile size h) "runtime header outside ordinary AArch64 EXEC/DYN profile"
  return (format.order,h)

theorem header_eq : ((header source.size).run source).value = runtimeHeader source := by
  simp only [header,runtimeHeader,GrowRead.value_bind,GrowRead.value_require,
    GrowRead.value_pure_instance,ElfDenotation.require]
  rfl

def sections (size : Nat) (order : ByteOrder) (h : HeaderValues .elf64) : GrowRead (List Section) := do
  GrowRead.require (0 < h.shoff.val && 0 < h.shnum.val && h.shnum.val < 65280 &&
    h.shentsize.val == 64 && 0 < h.shstrndx.val && h.shstrndx.val < h.shnum.val &&
    h.shoff.val+h.shnum.val*64 ≤ size && h.shoff.val+h.shnum.val*64 ≤ 2^64)
    "requires bounded ordinary named section table; extended numbering unsupported"
  (List.range h.shnum.val).mapM fun i => Schema.readRow order (sectionTable .elf64) (h.shoff.val+i*64)

theorem mapM_value (xs : List α) (f : α → GrowRead β) :
    ((xs.mapM f).run source).value = xs.mapM (fun x => ((f x).run source).value) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.mapM_cons,GrowRead.value_bind,GrowRead.value_pure_instance,ih]
    rfl

theorem sections_eq : ((sections source.size order h).run source).value = readSections source order h := by
  simp only [sections,readSections,GrowRead.value_bind,GrowRead.value_require,ElfDenotation.require]
  split
  · simpa only [Bind.bind,Except.bind,Pure.pure,Except.pure] using (mapM_value (List.range h.shnum.val) (fun i => Schema.readRow order (sectionTable .elf64) (h.shoff.val+i*64)))
  · rfl

def selectAt (size address : Nat) : GrowRead SectionSymbolNames.Layout := do
  let (order,h) ← header size
  let rows ← sections size order h
  GrowRead.lift (SectionSymbolNames.fromRows order address rows)

theorem lift_value (x : Except String α) : ((GrowRead.lift x).run source).value = x := by
  cases x <;> rfl

theorem select_eq : ((selectAt source.size address).run source).value = SectionSymbolNames.selectAt source address := by
  simp only [selectAt,SectionSymbolNames.selectAt,GrowRead.value_bind,header_eq,sections_eq,lift_value]

def cell (order : ByteOrder) (pool size offset : Nat) : GrowRead Cell := do
  let raw ← GrowRead.readSpan (⟨offset⟩ : Span 24)
  let (index,rest) := rowEquiv order raw
  let text ← cstringAt pool size index.toNat
  if clean : ∀ b ∈ text, b ≠ 0 then return ⟨index,rest,⟨text,clean⟩⟩
  else GrowRead.fail "CString reader returned embedded NUL"

theorem cell_eq : ((cell order pool size offset).run source).value = readCell source order pool size offset := by
  unfold cell readCell
  simp only [GrowRead.value_bind]
  cases raw : ((GrowRead.readSpan (⟨offset⟩ : Span 24)).run source).value with
  | error e => rfl
  | ok bytes =>
    simp only [Bind.bind,Except.bind]
    cases attached : MonadAttach.attach (((cstringAt pool size (rowEquiv order bytes).1.toNat).run source).value) with
    | error e =>
      have bad : ((cstringAt pool size (rowEquiv order bytes).1.toNat).run source).value = .error e := by
        cases h : ((cstringAt pool size (rowEquiv order bytes).1.toNat).run source).value with
        | error msg =>
          unfold MonadAttach.attach at attached
          rw [h] at attached
          cases attached
          rfl
        | ok value =>
          rw [SharedLoadGeometry.attach_ok _ h] at attached
          contradiction
      simp only [bad,RoleCore.readText,attached,Bind.bind,Except.bind]
    | ok value =>
      have valueEq : ((cstringAt pool size (rowEquiv order bytes).1.toNat).run source).value = .ok value.val := value.property
      have clean := RoleCore.cstring_clean valueEq
      simp only [RoleCore.readText,attached,Bind.bind,Except.bind,Pure.pure,Except.pure]
      simp only [valueEq]
      split
      · rfl
      · contradiction

def cells (layout : SectionSymbolNames.Layout) : GrowRead (List Cell) :=
  (List.range layout.count).mapM fun i => cell layout.order layout.poolOffset layout.poolSize (layout.offset+i*24)

theorem cells_eq : ((cells layout).run source).value = SectionSymbolNames.read source layout := by
  simp only [cells,mapM_value,cell_eq,SectionSymbolNames.read,readCells]

def read (size address : Nat) : GrowRead (SectionSymbolNames.Layout × List Cell) := do
  let layout ← selectAt size address
  let found ← cells layout
  return (layout,found)

theorem read_eq : ((read source.size address).run source).value = (do
    let layout ← SectionSymbolNames.selectAt source address
    return (layout,← SectionSymbolNames.read source layout)) := by
  simp only [read,GrowRead.value_bind,GrowRead.value_pure_instance,select_eq,cells_eq]
  rfl

end ElfDenotation.TracedSymbolNames
