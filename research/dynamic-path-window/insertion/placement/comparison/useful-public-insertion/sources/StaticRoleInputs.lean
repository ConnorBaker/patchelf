import StaticCellRole
import SectionNumericGeometry
import NamedPointAuthority
namespace ElfDenotation.TypedGapInsertion.StaticSites
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SymbolObservation SectionVersions
open NameOnly.RuntimeCore NamedSectionTable SharedDocument GapInsertion UsefulConstruction

/-- A scalar insertion may write the value field of the elected static symbols.
The source patch must supply exactly that role's integer word. All other selected
row positions and the stationary string namespace require a clear interval. -/
def staticGeometry (before : DirectBoundary.Boundary src) (pairs : List (Nat×Nat)) (d p : Location)
    (root pool : UInt64) (x : StaticFacts) : Bool :=
  field x.newStrings .offset == field x.oldStrings .offset &&
  ((List.range (field x.oldStrings .fileSize)).all fun j =>
    numericPoint before pairs d p (field x.oldStrings .offset+j) none) &&
  ((List.finRange x.cells.length).all fun i =>
    let base := field x.tab .offset+i.val*24
    (List.finRange 24).all fun j =>
      numericPoint before pairs d p (base+j.val) (symbolRole base (fixups x root pool i.val) j))

structure SourceInputs (src : Buffer) (before : DirectBoundary.Boundary src) (pairs : List (Nat×Nat))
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
  geometry : staticGeometry before pairs d p root pool x = true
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

theorem inputs_of_numeric
    (c : PlacementConditions reuse src before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (built : scheduleWithReuse reuse src before mode path = .ok w) (dc pc : Nat) {bind poolIndex : Nat} :
    let backing := sourceBacking reuse src before mode path rw relro wi li
    let d : Location := ⟨rw.offset.val-backing,rw.address.val-backing,requestedDynamicSize before mode path,dc⟩
    let p : Location := ⟨rx.offset.val+rx.fileSize.val,rx.address.val+rx.fileSize.val,requestedPoolSize before mode path,pc⟩
    let pairs := (sourceFields reuse src before mode path rx rw relro ri wi li di sym got ss ps).drop 17
    SourceInputs src before pairs placed bind poolIndex d p root pool x →
      Inputs src before w placed bind poolIndex d p root pool x := by
  intro backing d p pairs s
  have h := s.geometry
  simp only [staticGeometry,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨stationary,names⟩,rows⟩ := h
  refine ⟨s.sourceTab,s.sourceLink,s.sourceStrings,s.tab,s.stride,s.whole,s.link,s.strings,s.read,s.rowsFit,s.poolFit,s.grows,?_,?_,
    s.labelOne,s.localLabel,s.ownerOk,s.dynamicOne,s.poolOne,s.poolWord,s.poolRow,s.poolKind,s.poolAddress,s.poolOffset,
    s.poolSize,s.gotRow,s.gotKind,s.gotSize,s.rootBound,s.poolBound⟩
  · intro j
    rw [stationary]
    have support := source_point before pairs d p _ none (List.all_eq_true.mp names j.val (List.mem_range.mpr j.isLt))
    have bound : field x.oldStrings .offset+j.val < src.size := by
      have cap := s.poolFit
      rw [stationary] at cap
      have := s.grows
      have := j.isLt
      omega
    exact byte_of_authority c built _ _ bound support
  · intro i j
    let q := field x.tab .offset+i.val*24+j.val
    have mask := List.all_eq_true.mp (List.all_eq_true.mp rows i (by simp)) j (by simp)
    have support := source_point before pairs d p q _ mask
    have len : field x.tab .fileSize/24 = x.cells.length := by
      simpa using (List.mapM_eq_ok_iff_forall₂.mp s.read).length_eq
    have inside : q < src.size := by
      have cap := s.rowsFit
      have := i.isLt
      have := j.isLt
      dsimp [q]
      omega
    have wire := byte_of_authority c built q _ inside support
    have old : x.cells[i.val].raw before.image.order j = src.byte q := old_cell_wire s.read s.rowsFit i j
    rw [symbol_wire (base:=field x.tab .offset+i.val*24),old]
    exact wire
end ElfDenotation.TypedGapInsertion.StaticSites
