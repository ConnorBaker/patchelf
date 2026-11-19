import SingleSourceNewText
import SelectedCellTextRetention
import DirectBoundary
namespace ElfDenotation.SingleSourceRetained
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RuntimeTrailingRemoval

def symbolClear (before : DirectBoundary.Boundary source) (position width : Nat) : Bool :=
  before.symbolCells.all fun cell => decide
    (Apart (before.image.dynamic.pool.offset+cell.nameIndex.toNat) (cell.text.val.length+1) position width)

theorem symbolClear_sound (before : DirectBoundary.Boundary source)
    (checked : symbolClear before position width = true) :
    ∀ cell ∈ before.symbolCells, Apart (before.image.dynamic.pool.offset+cell.nameIndex.toNat)
      (cell.text.val.length+1) position width := by
  intro cell member
  exact of_decide_eq_true (List.all_eq_true.mp checked cell member)

theorem selected_cells_afterText (before : DirectBoundary.Boundary source)
    (fresh : RoleCore.Text) (fits : position+(fresh.val.length+1) ≤ source.size)
    (poolFits : before.image.dynamic.pool.offset+before.image.dynamic.pool.size ≤ source.size)
    (rows : Apart before.symbols.offset (before.symbols.count*24) position (fresh.val.length+1))
    (names : symbolClear before position (fresh.val.length+1) = true) :
    SymbolObservation.readCells (RuntimePoolText.write source position fresh fits) before.image.order
      before.image.dynamic.pool.offset before.image.dynamic.pool.size before.symbols.offset
      before.symbols.count = .ok before.symbolCells :=
  SymbolObservation.readCells_preserved source before.image.order _ _ _ _ _ fresh fits poolFits
    before.symbolCells before.symbolCellsRead rows (symbolClear_sound before names)

/-- Elected source names, including the version readers' real raw indices.
This is a finite retained-name policy, not a claim of complete hidden-consumer safety. -/
def nameRanges (b : DirectBoundary.Boundary source) : List (Nat × Nat) :=
  let pool := b.image.dynamic.pool.offset
  (b.image.versions.flatMap fun n => (pool+n.raw.file.val,n.filename.val.length+1) ::
    n.aux.map (fun a => (pool+a.raw.name.val,a.label.val.length+1))) ++
  ((b.definitions++b.definitionSection).flatMap fun d => d.auxiliaries.map
    (fun a => (pool+a.residual.1.val,a.text.val.length+1)))

def rangesClear (rs : List (Nat × Nat)) (position width : Nat) : Bool :=
  rs.all fun r => decide (Apart r.1 r.2 position width)

def admit (source : Buffer) (text : RoleCore.Text) : Except String Unit := do
  let b ← DirectBoundary.readBoundary source
  let pool := b.image.dynamic.pool
  require (decide (text.val.length+1 ≤ pool.size)) "new text does not fit pool"
  let pos := pool.offset+(pool.size-(text.val.length+1))
  let base := b.image.layout.program.offset.val+b.image.dynamic.rows.length*16
  require (symbolClear b pos (text.val.length+1) && symbolClear b base 16 &&
    rangesClear (nameRanges b) pos (text.val.length+1) && rangesClear (nameRanges b) base 16)
    "retained elected name aliases new write"
  let hash ← UsefulSuccess.hashSpans source b
  let families := b.image.versionSelection.toList.flatMap (fun s =>
      [(s.runtime.offset,s.runtime.size),(s.sectionArea.offset,s.sectionArea.size)]) ++
    b.definitionSelection.toList.flatMap (fun s =>
      [(s.runtime.offset,s.runtime.size),(s.sectionArea.offset,s.sectionArea.size)])
  let raw := [(0,64),(b.image.header.phoff.val,b.image.programs.length*56),
    (b.image.header.shoff.val,b.image.sections.rows.length*64),
    (b.symbols.offset,b.symbols.count*24)] ++ hash ++ families ++
    b.image.sections.rows[b.image.sections.shstrIndex]?.toList.map (fun r =>
      (SectionVersions.field r .offset,SectionVersions.field r .fileSize))
  require (rangesClear raw pos (text.val.length+1) && rangesClear raw base 16)
    "retained elected raw reader aliases new write"

def set (source : Buffer) (text : RoleCore.Text) : Except String Buffer := do
  admit source text
  SingleSourceNewText.set source text
end ElfDenotation.SingleSourceRetained
