import SharedWire
import FixedRootRemoval
open ElfDenotation Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore ScheduleAudit ScheduleMaterialization SharedDefinitionProbe
namespace PathWindowEdit

private def staticSymbols (source : Buffer) (before : DirectBoundary.Boundary source) := do
  let [symtab] := before.image.sections.rows.filter (fun r => SectionVersions.field r .kind == 2)
    | throw "unique SYMTAB missing"
  let size := SectionVersions.field symtab .fileSize
  require (SectionVersions.field symtab .entrySize == 24 && size%24 == 0) "SYMTAB stride"
  let some strings := before.image.sections.rows[SectionVersions.field symtab .link]?
    | throw "SYMTAB linked strings absent"
  require (SectionVersions.field strings .kind == 3) "SYMTAB link not STRTAB"
  let cells ← SymbolObservation.readCells source before.image.order
    (SectionVersions.field strings .offset) (SectionVersions.field strings .fileSize)
    (SectionVersions.field symtab .offset) (size/24)
  return (SectionVersions.field symtab .offset,cells)

private def sectionSite (order : ByteOrder) (cells : List SymbolObservation.Cell) (base owner address : Nat) :
    Except String Nat := do
  let [(cell,i)] := cells.zipIdx.filter (fun (s,_) =>
    s.rest ⟨0,by decide⟩ == 3 &&
    (scalar order 2 (fun j => s.rest ⟨2+j.val,by have := j.isLt; omega⟩)).val == owner)
    | throw "unique local STT_SECTION for selected section required"
  let value := (scalar64 order (fun j => cell.rest ⟨4+j.val,by have := j.isLt; omega⟩)).toNat
  require (value == address) "stale section symbol"
  return base+i*24+8

/-- Select the static section symbol through the DYNAMIC section's actual string-table link. -/
def poolSectionSite (source : Buffer) (before : DirectBoundary.Boundary source) : Except String Nat := do
  let image := before.image
  let owner := SectionVersions.field image.layout.sectionRow .link
  let some row := image.sections.rows[owner]? | throw "DYNAMIC linked string table missing"
  require (SectionVersions.field row .kind == 3 &&
    SectionVersions.field row .address == image.dynamic.pool.address &&
    SectionVersions.field row .offset == image.dynamic.pool.offset &&
    SectionVersions.field row .fileSize == image.dynamic.pool.size) "section and runtime string pools disagree"
  let (base,cells) ← staticSymbols source before
  sectionSite image.order cells base owner image.dynamic.pool.address

def qualifiedSites (source : Buffer) (before : DirectBoundary.Boundary source)
    : Except String (Nat × Nat × Nat) := do
  let root := before.image.layout.program.address.val
  require (SectionVersions.field before.image.layout.sectionRow .address == root)
    "selected SHT_DYNAMIC root mismatch"
  let (base,cells) ← staticSymbols source before
  let [(label,index)] := cells.zipIdx.filter (fun c => c.1.text.val == "_DYNAMIC".toUTF8.data.toList)
    | throw "ambiguous or absent _DYNAMIC"
  require ((label.rest ⟨0,by decide⟩).toNat / 16 == 0) "_DYNAMIC is not local"
  let owner := (scalar before.image.order 2 (fun i => label.rest ⟨2+i.val,by have := i.isLt; omega⟩)).val
  require (owner == 65521 || owner == before.image.layout.binding.index) "wrong _DYNAMIC owner"
  let value := (scalar64 before.image.order (fun i => label.rest ⟨4+i.val,by have := i.isLt; omega⟩)).toNat
  require (value == root) "stale source _DYNAMIC"
  let [got] := (before.image.sections.rows.zip before.image.sections.names).filter
    (fun pair => pair.2.val == ".got".toUTF8.data.toList) | throw "unique GOT absent"
  require (SectionVersions.field got.1 .kind == 1 && SectionVersions.field got.1 .fileSize >= 8)
    "GOT has no file-backed root word"
  let off := SectionVersions.field got.1 .offset
  let raw ← ((GrowRead.readSpan (⟨off⟩ : Span 8)).run source).value
  require ((scalar64 before.image.order raw).toNat == root) "stale source GOT0"
  let sectionSlot ← sectionSite before.image.order cells base before.image.layout.binding.index root
  return (base+index*24+8,off,sectionSlot)

private def changeRoot (b : Buffer) (doc : DirectBoundary.Boundary b)
    (nextBase nextVA nextSize : Nat) (payload : Buffer := b) : Except String Buffer := do
  let image := doc.image
  let dyn := image.layout.program
  let base := dyn.offset.val
  let size := dyn.fileSize.val
  let order := image.order
  let [(ph,idx)] := image.programs.zipIdx.filter (fun (p,_) => p.kind.val == 2) | throw "unique PT_DYNAMIC"
  let sh := image.layout.sectionRow
  let va := dyn.address.val
  require (SectionVersions.field sh .address == va && SectionVersions.field sh .offset == base &&
    SectionVersions.field sh .fileSize == size && ph.physicalAddress.val == va) "trial requires common views"
  let (sym,got,secSym) ← qualifiedSites b doc
  let p := image.header.phoff.val+56*idx
  let h := image.header.shoff.val+64*image.layout.binding.index
  let assignments := [(p+8,nextBase),(p+16,nextVA),(p+24,nextVA),(p+32,nextSize),(p+40,nextSize),
    (h+16,nextVA),(h+24,nextBase),(h+32,nextSize),(sym,nextVA),(got,nextVA),(secSym,nextVA)]
  let writes ← assignments.mapM fun (off,value) =>
    wireDemand b.size off 8 ((scalar64 order).symm (UInt64.ofNat value))
  return eagerBuffer writes (fun i => payload.byte i.val)

-- For this ELF64 experiment there is exactly one path and it is the first row.
def removeFirst (b : Buffer) (doc : DirectBoundary.Boundary b) (advance : Bool) : Except String Buffer := do
  if !advance then return ← FixedRootRemoval.remove b doc
  let tags := doc.image.dynamic.rows.map fun r => r.1.val
  let dyn := doc.image.layout.program
  let va := dyn.address.val
  let base := dyn.offset.val
  let size := dyn.fileSize.val
  require (FixedRootRemoval.leadingPath tags) "expected one leading path"
  require (FixedRootRemoval.tightExtent tags.length size dyn.memorySize.val) "trial expects a tight dynamic extent"
  let alignment := max 1 (SectionVersions.field doc.image.layout.sectionRow .alignment)
  if (va+16) % alignment == 0 then
    changeRoot b doc (base+16) (va+16) (size-16)
  else
    let shifted ← FixedRootRemoval.remove b doc
    changeRoot b doc base va (size-16) shifted

private def prependPath (b : Buffer) (doc : DirectBoundary.Boundary b) (mode : RequestedEffects.PathMode) (path : Text) (reuseBefore : Bool) : Except String Buffer := do
  let image := doc.image
  let dyn := image.layout.program
  let tags := image.dynamic.rows.map fun r => r.1.val
  require (tags.all fun tag => tag != 15 && tag != 29) "expected absent path"
  let base := dyn.offset.val
  let va := dyn.address.val
  let size := dyn.fileSize.val
  let used := (tags.length+1)*16
  let pool := image.dynamic.pool
  let getText := RoleCore.readText b pool.offset pool.size
  if reuseBefore then
    require (size == used && base >= 16 && va >= 16) "expected tight extent with room before root"
    require ((mapped (segments image.programs) (va-16) (size+16)).toOption == some (base-16)) "preceding mapped row"
    let row ← ((Schema.readRow image.order (dynamic .elf64) (base-16)).run b).value
    require (row.1.val == mode.tag && (getText row.2.1.val).toOption == some path) "preceding row does not denote request"
    changeRoot b doc (base-16) (va-16) (size+16)
  else
    require (used+16 <= size && used+16 <= SectionVersions.field image.layout.sectionRow .fileSize &&
      SectionVersions.field image.layout.sectionRow .offset == base) "no joint trailing capacity"
    let some code := (List.range pool.size).find? (fun i => (getText i).toOption == some path)
      | throw "requested text absent from source pool"
    let rowTag ← wireDemand b.size base 8 ((scalar64 image.order).symm (UInt64.ofNat mode.tag))
    let rowValue ← wireDemand b.size (base+8) 8 ((scalar64 image.order).symm (UInt64.ofNat code))
    let tail ← wireDemand b.size (base+16) used (fun i => b.byte (base+i.val))
    return eagerBuffer [rowTag,rowValue,tail] (fun i => b.byte i.val)


/-- The two bounded policies change the same ordered meaning. Semantic success
here certifies the actual decoded entries. Other consumer contracts are separate. -/
def realize (src : Buffer) (request : Option (RequestedEffects.PathMode × Text))
    (moveRoot : Bool) : Except String { target : Buffer //
      ∃ (before : DirectBoundary.Boundary src) (after : DirectBoundary.Boundary target),
        DirectBoundary.readBoundary src = .ok before ∧ DirectBoundary.readBoundary target = .ok after ∧
        DirectSpecification.entriesMeaning after.image =
          DirectSpecification.pathMeaning request (DirectSpecification.entriesMeaning before.image) } := do
  let before ← MonadAttach.attach (DirectBoundary.readBoundary src)
  let target ← match request with
    | none => removeFirst src before.val moveRoot
    | some (mode,path) => prependPath src before.val mode path moveRoot
  let after ← MonadAttach.attach (DirectBoundary.readBoundary target)
  if h : DirectSpecification.entriesMeaning after.val.image =
      DirectSpecification.pathMeaning request (DirectSpecification.entriesMeaning before.val.image) then
    return ⟨target,before.val,after.val,before.property,after.property,h⟩
  else throw "ordered request readback differs"

end PathWindowEdit
