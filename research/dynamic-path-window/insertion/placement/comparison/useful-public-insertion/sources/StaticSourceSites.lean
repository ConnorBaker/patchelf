import StaticQualified
import NamedSectionLayout
namespace ElfDenotation.TypedGapInsertion.StaticSites
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SymbolObservation SectionVersions
open NameOnly.RuntimeCore SharedDefinitionProbe NamedSectionTable SharedDocument

structure StaticFacts where
  tab : Section
  oldStrings : Section
  newStrings : Section
  poolRow : Section
  got : Section
  gotName : Text
  cells : List Cell
  label : Cell
  dynamicSection : Cell
  poolSection : Cell
  i : Nat
  k : Nat
  l : Nat

def fixups (x : StaticFacts) (root pool : UInt64) (i : Nat) : Option UInt64 :=
  if i = x.i ∨ i = x.k then some root else if i = x.l then some pool else none

/-- Only source reads, requested locations, and actual scheduled bytes enter this profile. -/
structure Inputs (src : Buffer) (before : DirectBoundary.Boundary src) (writes : ProgramSchedule src.size)
    (placed : List Section) (bind poolIndex : Nat) (d p : Location) (root pool : UInt64) (x : StaticFacts) : Prop where
  sourceTab : before.image.sections.rows.filter (fun r => field r .kind == 2) = [x.tab]
  sourceLink : before.image.sections.rows[field x.tab .link]? = some x.oldStrings
  sourceStrings : field x.oldStrings .kind = 3
  tab : placed.filter (fun r => field r .kind == 2) = [x.tab]
  stride : field x.tab .entrySize = 24
  whole : field x.tab .fileSize % 24 = 0
  link : placed[field x.tab .link]? = some x.newStrings
  strings : field x.newStrings .kind = 3
  read : readCells src before.image.order (field x.oldStrings .offset) (field x.oldStrings .fileSize)
      (field x.tab .offset) (field x.tab .fileSize/24) = .ok x.cells
  rowsFit : field x.tab .offset + (field x.tab .fileSize/24)*24 ≤ src.size
  poolFit : field x.newStrings .offset + field x.newStrings .fileSize ≤ src.size
  grows : field x.oldStrings .fileSize ≤ field x.newStrings .fileSize
  names : ∀ j : Fin (field x.oldStrings .fileSize),
    wordAt src writes (field x.newStrings .offset+j.val) = src.byte (field x.oldStrings .offset+j.val)
  rows : ∀ i : Fin x.cells.length, ∀ j : Fin 24, wordAt src writes (field x.tab .offset+i.val*24+j.val) =
    (edit before.image.order (fixups x root pool i.val) x.cells[i.val]).raw before.image.order j
  labelOne : x.cells.zipIdx.filter (fun e => label e.1) = [(x.label,x.i)]
  localLabel : (x.label.rest ⟨0,by decide⟩).toNat/16 = 0
  ownerOk : owner before.image.order x.label = 65521 ∨ owner before.image.order x.label = bind
  dynamicOne : x.cells.zipIdx.filter (fun e => isSection before.image.order bind e.1) = [(x.dynamicSection,x.k)]
  poolOne : x.cells.zipIdx.filter (fun e => isSection before.image.order poolIndex e.1) = [(x.poolSection,x.l)]
  poolWord : fixups x root pool x.l = some pool
  poolRow : placed[poolIndex]? = some x.poolRow
  poolKind : field x.poolRow .kind = 3
  poolAddress : field x.poolRow .address = p.address
  poolOffset : field x.poolRow .offset = p.offset
  poolSize : field x.poolRow .fileSize = p.size
  gotRow : (placed.zip before.image.sections.names).filter (fun e => e.2.val == ".got".toUTF8.data.toList) = [(x.got,x.gotName)]
  gotKind : field x.got .kind = 1
  gotSize : 8 ≤ field x.got .fileSize
  rootBound : root.toNat = d.address
  poolBound : pool.toNat = p.address

/-- The boundary-building caller provides its own decoded image equations and its mapped GOT read. -/
theorem sites (src : Buffer) (before : DirectBoundary.Boundary src) (writes : ProgramSchedule src.size)
    (x : StaticFacts) {bind poolIndex : Nat} (s : Inputs src before writes placed bind poolIndex d p root pool x)
    (after : DirectBoundary.Boundary (writes.emit src))
    (orderEq : after.image.order = before.image.order)
    (sections : after.image.sections.rows = placed) (names : after.image.sections.names = before.image.sections.names)
    (binding : after.image.layout.binding.index = bind) (poolLink : field after.image.layout.sectionRow .link = poolIndex)
    (rootVal : after.image.layout.program.address.val = d.address)
    (rootSec : field after.image.layout.sectionRow .address = d.address)
    (poolAdr : after.image.dynamic.pool.address = p.address) (poolPos : after.image.dynamic.pool.offset = p.offset)
    (poolLen : after.image.dynamic.pool.size = p.size)
    (gotRead : ((GrowRead.readSpan (⟨field x.got .offset⟩ : Span 8)).run (writes.emit src)).value = .ok raw)
    (gotWord : scalar64 before.image.order raw = root) :
    PathWindowEdit.qualifiedSites (writes.emit src) after =
      .ok (field x.tab .offset+x.i*24+8,field x.got .offset,field x.tab .offset+x.k*24+8) ∧
    PathWindowEdit.poolSectionSite (writes.emit src) after = .ok (field x.tab .offset+x.l*24+8) := by
  let values := fixups x root pool
  have read := edited_read src writes _ _ _ _ _ _ _ x.cells values s.read s.rowsFit s.poolFit s.grows s.names s.rows
  have selected := static_rows after x.tab x.newStrings (edited after.image.order values x.cells)
    (sections ▸ s.tab) s.stride s.whole (sections ▸ s.link) s.strings (orderEq ▸ read)
  constructor
  · exact qualified (i := x.i) (k := x.k) (v := root) after values x.cells selected (rootSec.trans rootVal.symm)
      s.labelOne s.localLabel (by rw [orderEq,binding]; exact s.ownerOk)
      (by simp [values,fixups]) (s.rootBound.trans rootVal.symm)
      (by rw [sections,names]; exact s.gotRow) s.gotKind s.gotSize gotRead
      (by rw [orderEq,gotWord]) (by rw [orderEq,binding]; exact s.dynamicOne)
      (by simp [values,fixups])
  · exact pool_site (i := x.l) (v := pool) after x.poolRow x.cells values selected (by rw [sections,poolLink]; exact s.poolRow)
      s.poolKind (s.poolAddress.trans poolAdr.symm) (s.poolOffset.trans poolPos.symm) (s.poolSize.trans poolLen.symm)
      (by rw [orderEq,poolLink]; exact s.poolOne) s.poolWord (s.poolBound.trans poolAdr.symm)
end ElfDenotation.TypedGapInsertion.StaticSites
