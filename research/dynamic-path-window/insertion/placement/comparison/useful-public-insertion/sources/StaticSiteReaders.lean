import StaticSelections
import PathWindowEdit
import Batteries.Tactic.OpenPrivate
namespace ElfDenotation.TypedGapInsertion.StaticSites
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SymbolObservation SectionVersions
open NameOnly.RuntimeCore SharedDefinitionProbe
open private staticSymbols sectionSite in PathWindowEdit.qualifiedSites

theorem static_rows (after : DirectBoundary.Boundary dst) (tab strings : Section) (cells : List Cell)
    (selected : after.image.sections.rows.filter (fun r => field r .kind == 2) = [tab])
    (stride : field tab .entrySize = 24) (whole : field tab .fileSize % 24 = 0)
    (link : after.image.sections.rows[field tab .link]? = some strings) (isStrings : field strings .kind = 3)
    (read : readCells dst after.image.order (field strings .offset) (field strings .fileSize)
      (field tab .offset) (field tab .fileSize/24) = .ok cells) :
    staticSymbols dst after = .ok (field tab .offset,cells) := by
  simp [staticSymbols,selected,stride,whole,link,isStrings,read,require,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem section_site (order : ByteOrder) (values : Nat → Option UInt64) (cells : List Cell)
    (one : cells.zipIdx.filter (fun e => isSection order index e.1) = [(old,i)])
    (wanted : values i = some v) :
    sectionSite order (edited order values cells) base index v.toNat = .ok (base+i*24+8) := by
  have sel := select_edited order values cells (isSection order index)
    (fun k cell => edit_section order (values k) cell index) one
  unfold isSection owner at sel
  unfold sectionSite
  rw [sel,wanted]
  have val := edit_value order v old
  unfold value at val
  simp only [val,beq_self_eq_true,require,↓reduceIte,Pure.pure,Except.pure,Bind.bind,Except.bind]


theorem pool_site (after : DirectBoundary.Boundary dst) (row : Section) (cells : List Cell) (values : Nat → Option UInt64)
    (statics : staticSymbols dst after = .ok (base,edited after.image.order values cells))
    (link : after.image.sections.rows[field after.image.layout.sectionRow .link]? = some row)
    (kind : field row .kind = 3) (address : field row .address = after.image.dynamic.pool.address)
    (off : field row .offset = after.image.dynamic.pool.offset) (size : field row .fileSize = after.image.dynamic.pool.size)
    (one : cells.zipIdx.filter (fun e => isSection after.image.order (field after.image.layout.sectionRow .link) e.1) = [(old,i)])
    (wanted : values i = some v) (fits : v.toNat = after.image.dynamic.pool.address) :
    PathWindowEdit.poolSectionSite dst after = .ok (base+i*24+8) := by
  have hit := section_site (base := base) after.image.order values cells one wanted
  rw [fits] at hit
  simp [PathWindowEdit.poolSectionSite,link,kind,address,off,size,statics,hit,require,Bind.bind,Except.bind,Pure.pure,Except.pure]

end ElfDenotation.TypedGapInsertion.StaticSites
