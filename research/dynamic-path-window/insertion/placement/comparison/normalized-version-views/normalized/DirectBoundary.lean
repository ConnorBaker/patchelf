import DirectSpecification
import SectionCoverage
import ProgramQueries
import SelectedVersionDefinitions
namespace ElfDenotation.DirectBoundary
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore LocalRoles RoleCore
open SharedDocument DirectSpecification
local instance : DecidableEq ByteOrder := fun a b => by cases a <;> cases b <;> simp <;> infer_instance
abbrev Range := Nat × Nat
private def contains (range : Range) (index : Nat) : Bool := range.1 ≤ index && index < range.1+range.2
private def field (row : SectionVersions.Section) := SectionVersions.field row

/-- Bundle of the SAME actual decoders; no alternative ELF representation. -/
structure Boundary (source : Buffer) where
  image : Image
  hashCapture : SelectedHash.Capture source image
  hashCaptureRead : SelectedHash.capture source image = .ok hashCapture
  definitionCapture : SelectedVersionDefinitions.Capture source image
  definitionCaptureRead : SelectedVersionDefinitions.capture source image = .ok definitionCapture
  imageRead : SharedDocument.decode source = .ok image

def Boundary.hash (before : Boundary source) := before.hashCapture.observation
def Boundary.symbols (before : Boundary source) := before.hashCapture.table
def Boundary.symbolCells (before : Boundary source) := before.hashCapture.cells
def Boundary.definitions (before : Boundary source) := before.definitionCapture.runtime
def Boundary.definitionSection (before : Boundary source) := before.definitionCapture.sectionRows
def Boundary.definitionSelection (before : Boundary source) := before.definitionCapture.selection
theorem Boundary.hashRead (before : Boundary source) : SelectedHash.read source before.image = .ok before.hash :=
  SelectedHash.capture_read before.hashCaptureRead
theorem Boundary.symbolsRead (before : Boundary source) : SelectedSymbols.select source before.image = .ok before.symbols := before.hashCapture.tableRead
theorem Boundary.symbolCellsRead (before : Boundary source) : SymbolObservation.readCells source before.image.order before.image.dynamic.pool.offset
    before.image.dynamic.pool.size before.symbols.offset before.symbols.count = .ok before.symbolCells := before.hashCapture.cellsRead
theorem Boundary.hashSymbols (before : Boundary source) : before.hash.symbols = before.symbolCells.map SelectedSymbols.meaning := before.hashCapture.symbols_eq
theorem Boundary.definitionsRead (before : Boundary source) : SelectedVersionDefinitions.readSelected source before.image =
    .ok (before.definitionSelection,before.definitions) := SelectedVersionDefinitions.capture_read before.definitionCaptureRead

def readBoundary (source : Buffer) : Except String (Boundary source) := do
  let image ← MonadAttach.attach (SharedDocument.decode source)
  let hash ← MonadAttach.attach (SelectedHash.capture source image.val)
  let definitions ← MonadAttach.attach (SelectedVersionDefinitions.capture source image.val)
  return ⟨image.val,hash.val,hash.property,definitions.val,definitions.property,image.property⟩

/-- Reached numeric pool occurrences, derived from the SAME actual readers.
The source image remains the exact decoded image; this is a reference-use view. -/
def effectiveBindings (before : Boundary source) : List SharedSectionFormat.Binding :=
  (before.image.sections.bindings ++ [(⟨before.symbols.poolIndex,.pool⟩ : SharedSectionFormat.Binding)] ++
    before.definitionSelection.toList.map (fun selected => (⟨selected.poolIndex,.pool⟩ : SharedSectionFormat.Binding))).eraseDups

local instance (q : TypedObservations.Query) : DecidableEq (TypedObservations.Query.Result q) := by
  cases q <;> simp only [TypedObservations.Query.Result] <;> infer_instance
local instance (view : SegmentView) (size : Nat) : Decidable (view.WellFormed size) := by
  unfold SegmentView.WellFormed; infer_instance

private def samePoolRow (image : Image) (row : SectionVersions.Section) : Bool :=
  field row .kind == 3 && field row .address == image.dynamic.pool.address &&
    field row .offset == image.dynamic.pool.offset && field row .fileSize == image.dynamic.pool.size
private def symbolRow (before : Boundary source) (row : SectionVersions.Section) : Bool :=
  field row .kind == 11 && (before.image.dynamic.rows.any fun r =>
    r.1.val == 6 && r.2.1.val == field row .address) && field row .offset == before.symbols.offset &&
    field row .fileSize == before.symbols.count*24
private def versionIndex (image : Image) (index : Nat) : Bool :=
  image.sections.bindings.any fun b => b.index == index && b.role == .versions

/-- Actual read success supplies uniqueness, runtime/SHT mapping and pool linkage.
A renamed typed section remains the interpreted definition row. -/
private def definitionRow (before : Boundary source) (row : SectionVersions.Section) : Bool :=
  !before.definitions.isEmpty && field row .kind == 0x6ffffffd &&
    before.image.dynamic.rows.any fun r => r.1.val == 0x6ffffffc && r.2.1.val == field row .address

/-- Byte supports come from actual table discovery and the existing wire schemas.
Only filename/auxName are selected; count/chain/address references are excluded. -/
def referenceFields (before : Boundary source) : List Range :=
  (List.range before.symbols.count).map (fun i => (before.symbols.offset+i*24,4)) ++
  (before.image.needSupports.flatMap fun need =>
    (locate SharedFormat.Versions.needDecl.schema .name).toList.map (fun f =>
      (need.coordinate+f.offset,f.width)) ++ need.aux.flatMap fun aux =>
        (locate SharedFormat.Versions.auxDecl.schema .name).toList.map fun f =>
          (aux.coordinate+f.offset,f.width)) ++
  before.definitions.flatMap fun definition => definition.auxiliaries.flatMap fun aux =>
    (locate SelectedVersionDefinitions.auxDecl.schema .name).toList.map fun f =>
      (aux.coordinate+f.offset,f.width)

/-- Actual non-name schema columns, using the shared locator rather than a second offset table. -/
private def nonNameRanges (schema : Schema) (offset : Nat) : List Range :=
  schema.filterMap fun (slot,_) =>
    if slot == .name then none else (locate schema slot).map fun f => (offset+f.offset,f.width)

/-- Every interpreted residual scalar overrides ANY semantic-name exception, including cross-record aliases.
This conservative raw-field policy is separate from future equivalent link/record repacking. -/
private def fixedRanges (before : Boundary source) : List Range :=
  (List.range before.symbols.count).map (fun i => (before.symbols.offset+i*24+4,20)) ++
  (before.image.needSupports.flatMap fun need =>
    nonNameRanges SharedFormat.Versions.needDecl.schema need.coordinate ++
    need.aux.flatMap fun aux => nonNameRanges SharedFormat.Versions.auxDecl.schema aux.coordinate) ++
  before.definitions.flatMap fun definition =>
    (definition.coordinate,rowSize SelectedVersionDefinitions.definitionDecl.schema) ::
    definition.auxiliaries.flatMap fun aux =>
      nonNameRanges SelectedVersionDefinitions.auxDecl.schema aux.coordinate

/-- Independent process windows override the semantic exception, including
unrecognized metadata, ordinary allocated sections, and non-TLS NOBITS. -/
def independentRows (before : Boundary source) : List SectionVersions.Section :=
  (before.image.sections.rows.zipIdx.filter fun (row,index) =>
    !symbolRow before row && !versionIndex before.image index && !definitionRow before row).map Prod.fst

def protectedRanges (before : Boundary source) : List Range :=
  let image := before.image
  let independent := (independentRows before).filter fun row =>
    field row .flags / 2 % 2 == 1 && field row .flags / 1024 % 2 == 0 &&
      field row .kind != 6 && 0 < field row .fileSize
  let process := independent.flatMap fun row => image.programs.filterMap fun load =>
    let lo := max (field row .address) load.address.val
    let hi := min (field row .address+field row .fileSize) (load.address.val+load.fileSize.val)
    if load.kind.val == 1 && lo < hi then some (load.offset.val+lo-load.address.val,hi-lo) else none
  let payload := ((TypedObservations.payloadRows before.image.programs).filter fun p =>
    p.kind.val != 0x6474e552).map fun p => (p.offset.val,p.fileSize.val)
  let names := image.sections.rows[image.sections.shstrIndex]?.toList.map fun row =>
    (field row .offset,field row .fileSize)
  (image.dynamic.pool.offset,image.dynamic.pool.size) ::
    (fixedRanges before ++ process ++ payload ++ names ++ image.retained.map fun r => (r.offset,r.size))

/-- Zero-fill stays retained; the actual caller derives reclaim excluding hard aliases. -/
def retainByteWith (reclaim : Nat → Bool) (before : Boundary source) (address : Nat) (load : Program) : Bool :=
  match load.loadView.fileIndex address with
  | none => true
  | some index => if reclaim index then false else !(referenceFields before).any (fun range => contains range index) ||
      (protectedRanges before).any (fun range => contains range index)

def ContributorWith (reclaim : Nat → Bool) (before : Boundary source) (target : Buffer) (address : Nat)
    (old fresh : Program) : Prop :=
  fresh.flags = old.flags ∧ (retainByteWith reclaim before address old = true →
    fresh.loadView.byteAt target.bytes address = old.loadView.byteAt source.bytes address)
instance : Decidable (ContributorWith reclaim before target address old fresh) := by
  unfold ContributorWith; infer_instance

def processPointWith (reclaim : Nat → Bool) (before : Boundary source) (after : Boundary target) (address : Nat) : Bool :=
  decide (List.Forall₂ (ContributorWith reclaim before target address)
    (FiniteLoadFrame.active before.image.programs address) (FiniteLoadFrame.active after.image.programs address))

/-- Source-owned universal relation, independent of the diagnostic work budget.
Ordered flags/multiplicity remain observed even at semantic reference fields. -/
def ProcessFrameWith (reclaim : Nat → Bool) (before : Boundary source) (after : Boundary target) : Prop :=
  ∀ row ∈ processRows before.image, ∀ address,
    field row .address ≤ address → address < field row .address+field row .fileSize →
    List.Forall₂ (ContributorWith reclaim before target address)
      (FiniteLoadFrame.active before.image.programs address) (FiniteLoadFrame.active after.image.programs address)

def processCheckWith (reclaim : Nat → Bool) (before : Boundary source) (after : Boundary target) : Bool :=
  (processRows before.image).all fun row =>
    (List.range (field row .fileSize)).all fun i => processPointWith reclaim before after (field row .address+i)

theorem processCheckWith_sound (reclaim : Nat → Bool) (checked : processCheckWith reclaim before after = true) : ProcessFrameWith reclaim before after := by
  intro row member address low high
  have outer := List.all_eq_true.mp checked row member
  have inside : address-field row .address ∈ List.range (field row .fileSize) := by
    simp only [List.mem_range]; omega
  have point := List.all_eq_true.mp outer (address-field row .address) inside
  have same : field row .address+(address-field row .address) = address := by omega
  simpa [processPointWith,same] using point

abbrev retainByte (before : Boundary source) (address : Nat) (load : Program) :=
  retainByteWith (fun _ => false) before address load
abbrev Contributor (before : Boundary source) (target : Buffer) (address : Nat) (old fresh : Program) :=
  ContributorWith (fun _ => false) before target address old fresh
abbrev processPoint (before : Boundary source) (after : Boundary target) (address : Nat) :=
  processPointWith (fun _ => false) before after address
abbrev ProcessFrame (before : Boundary source) (after : Boundary target) :=
  ProcessFrameWith (fun _ => false) before after
abbrev processCheck (before : Boundary source) (after : Boundary target) :=
  processCheckWith (fun _ => false) before after
theorem processCheck_sound (checked : processCheck before after = true) : ProcessFrame before after :=
  processCheckWith_sound (fun _ => false) checked

/-- Explicit finite consumer registry for this experiment, not ELF validity.
Nonstring numeric values and their old raw supports remain retained. -/
def knownTags : List Nat :=
  [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,
   32,33,34,35,36,37,0x6ffffef5,0x6ffffff0,0x6ffffff9,0x6ffffffa,0x6ffffffb,
   0x6ffffffc,0x6ffffffd,0x6ffffffe,0x6fffffff,0x6ffffefa,0x6ffffefb,0x6ffffefc,0x7ffffffd,0x7fffffff]

def profileChecks (before : Boundary source) : List (String × Bool) :=
  let image := before.image
  let linked := (image.sections.rows.zipIdx).all fun (row,index) =>
    let usesPool := image.sections.rows[field row .link]?.any (samePoolRow image)
    !usesPool || symbolRow before row || definitionRow before row || image.sections.bindings.any (fun b =>
      b.index == index && (b.role == .dynamic || b.role == .versions)) ||
      (index == image.sections.shstrIndex && samePoolRow image row)
  [("knownDynamicTags",image.dynamic.entries.all fun e => knownTags.contains e.row.1.val),
   ("coveredPoolLinkedSections",linked),
   ("presentPath",(image.dynamic.entries.filter fun e => e.row.1.val == 15 || e.row.1.val == 29).length == 1),
   ("actualGNUClosure",match before.hash.gnu with
      | none => false
      | some p => decide (SymbolHash.SourceGNUValid (SelectedHash.gnuTable before.hash.symbols.length p)
          (SelectedHash.names before.hash.symbols))),
   ("actualSysVClosure",match before.hash.sysv with
      | none => true
      | some p => decide (SymbolHash.SourceSysVValid (SelectedHash.sysvTable before.hash.symbols.length p)
          (SelectedHash.names before.hash.symbols) (fun _ => true)))]

def sectionCoherence (image : Image) : Bool :=
  @decide (SectionContentCoherence image) (SectionCoverage.decideSectionCoherence image)

theorem sectionCoherence_sound (checked : sectionCoherence image = true) : SectionContentCoherence image := by
  exact @of_decide_eq_true _ (SectionCoverage.decideSectionCoherence image) checked

private def rawRangeEqualWithMask (reclaim : Nat → Bool) (source target : Buffer) (range : Range) : Bool :=
  (List.range range.2).all fun i => if reclaim (range.1+i) then true else
    fileByte source.bytes (range.1+i) == fileByte target.bytes (range.1+i)
private def readable (old fresh : List Nat) : Bool :=
  match old,fresh with
  | [a],[b] => b%8/4 == 1 && (!(b/2%2 == 1) || a/2%2 == 1)
  | _,_ => false
private def metadataProtection (before after : Image) : Bool :=
  readable (ownerFlags before.programs before.dynamic.pool.address before.dynamic.pool.size)
    (ownerFlags after.programs after.dynamic.pool.address after.dynamic.pool.size) &&
  match before.versionSelection,after.versionSelection with
  | none,none => true
  | some old,some fresh => readable (ownerFlags before.programs old.address old.runtime.size)
      (ownerFlags after.programs fresh.address fresh.runtime.size)
  | _,_ => false
local instance (p : Program) (address size : Nat) : Decidable (covers p address size) := by
  unfold covers; infer_instance
private def dynamicProtection (before after : Image) : Bool :=
  before.programs.all fun old => old.kind.val != 2 || before.programs.all fun range =>
    range.kind.val != 0x6474e552 || !(decide (covers range old.address.val old.memorySize.val)) ||
      after.programs.any fun fresh => fresh.kind.val == 2 && after.programs.any fun r =>
        r.kind.val == 0x6474e552 && decide (covers r fresh.address.val fresh.memorySize.val)

/-- Finite selected TLS checks; huge zero tails use shape and initialized bytes.
Every compared descriptor is selected from its ACTUAL object's role list. -/
def typedChecks (before : Boundary source) (after : Boundary target) : List (String × Bool) :=
  let oldTLS := TypedObservations.tlsRows before.image.programs
  let newTLS := TypedObservations.tlsRows after.image.programs
  [("payloadShapes",decide (TypedObservations.observePrograms source before.image.programs .payloadShapes =
       TypedObservations.observePrograms target after.image.programs .payloadShapes)),
   ("payloadBytes",((TypedObservations.payloadRows before.image.programs).zipIdx).all fun (p,index) =>
       p.kind.val == 0x6474e552 || (List.range p.fileSize.val).all fun i =>
         decide (TypedObservations.observePrograms source before.image.programs (.payloadByte index i) =
           TypedObservations.observePrograms target after.image.programs (.payloadByte index i))),
   ("tlsShapes",decide (TypedObservations.observePrograms source before.image.programs .tlsShapes =
       TypedObservations.observePrograms target after.image.programs .tlsShapes)),
   ("tlsInitialized",(oldTLS.zip newTLS).all fun (old,fresh) =>
       decide (old.loadView.WellFormed source.size) && decide (fresh.loadView.WellFormed target.size) &&
       (List.range old.fileSize.val).all fun i =>
         decide (ProgramObservations.templateByte source old i = ProgramObservations.templateByte target fresh i) &&
         decide (TLSMapping.initializer source before.image.programs old i =
           TLSMapping.initializer target after.image.programs fresh i))]

def pathChecks (before : Boundary source) (after : Boundary target)
    (mode : RequestedEffects.PathMode) (text : Text) : List (String × Bool) :=
  let paths := (entriesMeaning after.image).filter fun e => e.tag == 15 || e.tag == 29
  let nonpath := fun image => (entriesMeaning image).filter fun e => e.tag != 15 && e.tag != 29
  [("requestedPath",decide (paths = [⟨mode.tag,some text,0⟩])),
   ("orderedNonpath",decide (nonpath before.image = nonpath after.image)),
   ("fullNeedAux",decide (before.image.versions.map SharedFormat.Versions.NeedRecord.meaning =
       after.image.versions.map SharedFormat.Versions.NeedRecord.meaning))]

def checksForWithMask (reclaim : Nat → Bool) (before : Boundary source) (after : Boundary target) (requested : List (String × Bool))
    (roleCheck sectionCheck : Bool) : List (String × Bool) :=
  let old := before.image
  let fresh := after.image
  [("sourceSectionCoherence",sectionCoherence old),("targetSectionCoherence",sectionCoherence fresh)] ++ requested ++ [
   ("fullDefinitions",decide (before.definitions.map SelectedVersionDefinitions.meaning =
       after.definitions.map SelectedVersionDefinitions.meaning)),
   ("symbols",decide (before.hash.symbols = after.hash.symbols)),
   ("hashOrder",decide (before.hash.order = after.hash.order)),
   ("hashGNU",decide (before.hash.gnu = after.hash.gnu)),
   ("hashSysV",decide (before.hash.sysv = after.hash.sysv)),
   ("headerMeaning",decide (headerIdentity old = headerIdentity fresh)),
   ("roleCertificate",roleCheck),
   ("sectionNames",decide (old.sections.names = fresh.sections.names)),
   ("sectionCertificate",sectionCheck),
   ("oldPoolBytes",rawRangeEqualWithMask reclaim source target (old.dynamic.pool.offset,old.dynamic.pool.size)),
   ("opaque",decide (opaqueMeaning old = opaqueMeaning fresh)),
   ("metadataProtection",metadataProtection old fresh),
   ("dynamicProtection",dynamicProtection old fresh)] ++ typedChecks before after ++
   [("process",processCheckWith reclaim before after)]

def checksWithMask (reclaim : Nat → Bool) (before : Boundary source) (after : Boundary target)
    (mode : RequestedEffects.PathMode) (text : Text) (roleCheck sectionCheck : Bool) : List (String × Bool) :=
  checksForWithMask reclaim before after (pathChecks before after mode text) roleCheck sectionCheck

abbrev checksWith (before : Boundary source) (after : Boundary target) (mode : RequestedEffects.PathMode)
    (text : Text) (roleCheck sectionCheck : Bool) :=
  checksWithMask (fun _ => false) before after mode text roleCheck sectionCheck

/-- Compatibility wrapper retains the original exact descriptor/section checks. -/
def checks (before : Boundary source) (after : Boundary target) (mode : RequestedEffects.PathMode)
    (text : Text) : List (String × Bool) :=
  checksWith before after mode text (decide (roleDescriptors before.image = roleDescriptors after.image))
    (decide (sectionIdentity before.image = sectionIdentity after.image))

/-- Explicit diagnostic work bound; neither ELF validity nor producer admission.
The universal processCheck_sound theorem has no work-bound assumption. -/
def work (before : Boundary source) : Nat :=
  ((processRows before.image).map fun r => field r .fileSize).sum +
  ((before.image.sections.rows.filter fun r => field r .flags / 2 % 2 == 1 && field r .kind != 8).map
    fun r => field r .fileSize).sum +
  ((TypedObservations.payloadRows before.image.programs).map fun p => p.fileSize.val).sum +
  ((TypedObservations.tlsRows before.image.programs).map fun p => p.fileSize.val).sum + before.image.dynamic.pool.size

#print axioms processCheck_sound
#print axioms sectionCoherence_sound

/-- Universal all-input equality to the pre-refactor comparison, including labels/order. -/
theorem checksWithMask_eq_original (reclaim : Nat → Bool) (before : Boundary source) (after : Boundary target)
    (mode : RequestedEffects.PathMode) (text : Text) (roleCheck sectionCheck : Bool) :
    checksWithMask reclaim before after mode text roleCheck sectionCheck =
  (let old := before.image
  let fresh := after.image
  let paths := (entriesMeaning fresh).filter fun e => e.tag == 15 || e.tag == 29
  let nonpath := fun image => (entriesMeaning image).filter fun e => e.tag != 15 && e.tag != 29
  [("sourceSectionCoherence",sectionCoherence old),("targetSectionCoherence",sectionCoherence fresh),
   ("requestedPath",decide (paths = [⟨mode.tag,some text,0⟩])),
   ("orderedNonpath",decide (nonpath old = nonpath fresh)),
   ("fullNeedAux",decide (old.versions.map SharedFormat.Versions.NeedRecord.meaning =
       fresh.versions.map SharedFormat.Versions.NeedRecord.meaning)),
   ("fullDefinitions",decide (before.definitions.map SelectedVersionDefinitions.meaning =
       after.definitions.map SelectedVersionDefinitions.meaning)),
   ("symbols",decide (before.hash.symbols = after.hash.symbols)),
   ("hashOrder",decide (before.hash.order = after.hash.order)),
   ("hashGNU",decide (before.hash.gnu = after.hash.gnu)),
   ("hashSysV",decide (before.hash.sysv = after.hash.sysv)),
   ("headerMeaning",decide (headerIdentity old = headerIdentity fresh)),
   ("roleCertificate",roleCheck),
   ("sectionNames",decide (old.sections.names = fresh.sections.names)),
   ("sectionCertificate",sectionCheck),
   ("oldPoolBytes",rawRangeEqualWithMask reclaim source target (old.dynamic.pool.offset,old.dynamic.pool.size)),
   ("opaque",decide (opaqueMeaning old = opaqueMeaning fresh)),
   ("metadataProtection",metadataProtection old fresh),
   ("dynamicProtection",dynamicProtection old fresh)] ++ typedChecks before after ++
   [("process",processCheckWith reclaim before after)]) := rfl
end ElfDenotation.DirectBoundary

namespace ElfDenotation.UsefulSuccess
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore
open NameOnly.RuntimeCore SharedDocument DirectSpecification
abbrev R := Nat × Nat
def hashSpans (source : Buffer) (b : DirectBoundary.Boundary source) : Except String (List R) := do
  let mut spans := []
  match ← SelectedHash.readSysVHeader source b.image with
  | none => if b.hash.sysv.isSome then throw "SysV source payload/header mismatch"
  | some (offset,h) =>
    let g ← SelectedHash.sysvGeometry b.hash.symbols.length source.size b.image h
    if !b.hash.sysv.isSome then throw "SysV source payload/header mismatch"
    spans := spans ++ [(offset,8),(g.bucketsOffset,h.buckets.toNat*4),(g.chainsOffset,h.count.toNat*4)]
  match ← SelectedHash.readGNUHeader source b.image with
  | none => if b.hash.gnu.isSome then throw "GNU source payload/header mismatch"
  | some (offset,h) =>
    let g ← SelectedHash.gnuGeometry b.hash.symbols.length source.size b.image h
    if !b.hash.gnu.isSome then throw "GNU source payload/header mismatch"
    spans := spans ++ [(offset,16),(g.bloomOffset,h.bloomCount.toNat*8),
      (g.bucketsOffset,h.buckets.toNat*4),(g.chainsOffset,g.chainCount*4)]
  return spans
end ElfDenotation.UsefulSuccess
