import ShrinkSpanFrame
import RetainedSymbolCells
import StaticSiteReaders
namespace ElfDenotation.SameRootShrink
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SymbolObservation SectionVersions
open SharedDocument NameOnly.RuntimeCore GapInsertion ScheduleMaterialization TypedGapInsertion.StaticSites
open private staticSymbols sectionSite in PathWindowEdit.qualifiedSites

abbrev SpanFrame (before : DirectBoundary.Boundary src) (index : Nat) (target : Buffer) :=
  ∀ off width, Clear before index off width → ∀j : Fin width, target.byte (off+j.val) = src.byte (off+j.val)

theorem SpanFrame.read {before : DirectBoundary.Boundary src} (frame : SpanFrame before index target)
    (size : target.size = src.size) (clear : Clear before index base total)
    (left : base ≤ off) (right : off+width ≤ base+total) :
    ((GrowRead.readSpan (⟨off⟩ : Span width)).run target).value =
      ((GrowRead.readSpan (⟨off⟩ : Span width)).run src).value := by
  have fits : off+width ≤ src.size := right.trans clear.1
  have ft : off + width ≤ target.size := size ▸ fits
  rw [GrowRead.readSpan_field _ _ ft,GrowRead.readSpan_field _ _ fits]
  apply congrArg Except.ok
  funext k
  have hk := k.isLt
  have j : off+k.val-base < total := by omega
  have eq := frame _ _ clear ⟨off+k.val-base,j⟩
  have bound : off+k.val < src.size := by omega
  have bound' : off+k.val < target.size := size ▸ bound
  simpa only [Fin.val_mk,show base+(off+k.val-base) = off+k.val by omega,Buffer.byte,Field.getBytes,Field.index,Span.field,
    dite_eq_left bound,dite_eq_left bound'] using eq

/-- Static table, linked names, and GOT are chosen from the source. Both public
recognizers then return their old results against the new boundary. -/
theorem static_sites (before : DirectBoundary.Boundary src) (after : DirectBoundary.Boundary target)
    (frame : SpanFrame before index target) (size : target.size = src.size)
    (tab strings poolRow got : Section) (name : Text) (cells : List Cell)
    (oldTab : before.image.sections.rows.filter (fun r => field r .kind == 2) = [tab])
    (oldLink : before.image.sections.rows[field tab .link]? = some strings)
    (stride : field tab .entrySize = 24) (whole : field tab .fileSize % 24 = 0) (strKind : field strings .kind = 3)
    (read : readCells src before.image.order (field strings .offset) (field strings .fileSize)
      (field tab .offset) (field tab .fileSize/24) = .ok cells)
    (tabClear : Clear before index (field tab .offset) ((field tab .fileSize/24)*24))
    (strClear : Clear before index (field strings .offset) (field strings .fileSize))
    (gotClear : Clear before index (field got .offset) 8)
    (oldGot : (before.image.sections.rows.zip before.image.sections.names).filter (fun pair => pair.2.val == ".got".toUTF8.data.toList) = [(got,name)])
    (oldPool : before.image.sections.rows[field before.image.layout.sectionRow .link]? = some poolRow)
    (ord : after.image.order = before.image.order) (root : after.image.layout.program.address = before.image.layout.program.address)
    (secRoot : field after.image.layout.sectionRow .address = field before.image.layout.sectionRow .address)
    (bindIdx : after.image.layout.binding.index = before.image.layout.binding.index)
    (poolIdx : field after.image.layout.sectionRow .link = field before.image.layout.sectionRow .link)
    (pool : after.image.dynamic.pool = before.image.dynamic.pool)
    (newTab : after.image.sections.rows.filter (fun r => field r .kind == 2) = [tab])
    (newLink : after.image.sections.rows[field tab .link]? = some strings)
    (newPool : after.image.sections.rows[field before.image.layout.sectionRow .link]? = some poolRow)
    (newGot : (after.image.sections.rows.zip after.image.sections.names).filter (fun pair => pair.2.val == ".got".toUTF8.data.toList) = [(got,name)]) :
    PathWindowEdit.qualifiedSites target after = PathWindowEdit.qualifiedSites src before ∧
      PathWindowEdit.poolSectionSite target after = PathWindowEdit.poolSectionSite src before := by
  have moved := RetainedSymbolCells.readCells_prefix (target := target) read (newPool := field strings .offset)
    (fun i hi bytes h => (frame.read size tabClear (by omega) (by omega)).trans h)
    (Nat.le_refl _) (size ▸ strClear.1) (frame _ _ strClear)
  have orig := static_rows before tab strings cells oldTab stride whole oldLink strKind read
  have next := static_rows after tab strings cells newTab stride whole newLink strKind (ord ▸ moved)
  have gotRead := frame.read size gotClear (Nat.le_refl _) (Nat.le_refl _)
  constructor
  · simp only [PathWindowEdit.qualifiedSites,ord,root,secRoot,bindIdx,oldGot,newGot,orig,next,gotRead]
  · simp only [PathWindowEdit.poolSectionSite,ord,poolIdx,pool,oldPool,newPool,orig,next]
end ElfDenotation.SameRootShrink
