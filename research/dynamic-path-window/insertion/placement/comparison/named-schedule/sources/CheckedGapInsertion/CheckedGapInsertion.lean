import GapInsertion
import InsertionContext
import GNURoleQuery
import InsertionInverse
namespace ElfDenotation.CheckedGapInsertion
open Growth LocalRoles RoleCore DirectBoundary

/-- The selected symbol table and GNU hash are observed through their referents. -/
def entries (im : SharedDocument.Image) :=
  (DirectSpecification.entriesMeaning im).map fun e =>
    if e.tag == 6 || e.tag == 0x6ffffef5 then {e with scalar := 0} else e

structure View where
  ordered : List DirectSpecification.EntryMeaning
  needs : List LocalRoles.VersionNeed.Need
  definitions : List SelectedVersionDefinitions.Meaning
  gnu : GNURoleQuery.View
  size : Nat
  context : InsertionContext.Observation
  deriving DecidableEq

/-- Declared gABI address alignment of each active section. -/
def sectionAligned (row : SectionVersions.Section) : Bool :=
  let alignment := SectionVersions.field row .alignment
  SectionVersions.field row .kind == 0 || alignment == 0 ||
    (2 ^ Nat.log2 alignment == alignment && SectionVersions.field row .address % alignment == 0)

/-- ELF64 dynamic entries contain eight-byte words in the file and the memory image. -/
def alignedImage (image : SharedDocument.Image) : Bool :=
  image.sections.rows.all sectionAligned &&
    image.layout.program.offset.val % 8 == 0 && image.layout.program.address.val % 8 == 0

/-- The actual executable interpretation returns its query law by construction. -/
def meaning (before : Boundary source) (watch : InsertionContext.Watch) : Except String
    {view : View // view.ordered = entries before.image ∧
      GNURoleQuery.Answers before.hash (GNURoleQuery.roles before.image) view.gnu} := do
  require (alignedImage before.image) "invalid ELF section or DYNAMIC alignment"
  let context ← InsertionContext.observe source before watch
  let gnu ← GNURoleQuery.observe before.hash (GNURoleQuery.roles before.image)
  return ⟨⟨entries before.image,before.image.versions.map SharedFormat.Versions.NeedRecord.meaning,
    before.definitions.map SelectedVersionDefinitions.meaning,gnu.val,source.size,context⟩,rfl,gnu.property⟩

def applyRequest (request : Option (RequestedEffects.PathMode × Text)) (old : View) : View :=
  {old with ordered := DirectSpecification.pathMeaning request old.ordered}

def Effect (before : Boundary src) (after : Boundary dst)
    (request : Option (RequestedEffects.PathMode × Text)) (watch : InsertionContext.Watch) : Prop :=
  ∃ old new, meaning before watch = .ok old ∧ meaning after watch = .ok new ∧
    new.val = applyRequest request old.val

theorem Effect.ordered (effect : Effect before after request watch) :
    entries after.image = DirectSpecification.pathMeaning request (entries before.image) := by
  obtain ⟨old,new,_,_,same⟩ := effect
  simpa only [applyRequest,old.property.1,new.property.1] using congrArg View.ordered same

theorem Effect.allQueries (effect : Effect before after request watch) :
    GNURoleQuery.Agreement before.hash after.hash (GNURoleQuery.roles before.image) (GNURoleQuery.roles after.image) := by
  obtain ⟨old,new,_,_,same⟩ := effect
  have gnu := congrArg View.gnu same
  exact GNURoleQuery.Answers.trans old.property.2 new.property.2 (by simpa only [applyRequest] using gnu.symm)

def certify (before : Boundary src) (after : Boundary dst)
    (request : Option (RequestedEffects.PathMode × Text)) (watch : InsertionContext.Watch) :
    Except String (PLift (Effect before after request watch)) := do
  let old ← MonadAttach.attach (meaning before watch)
  let new ← MonadAttach.attach (meaning after watch)
  if same : new.val.val = applyRequest request old.val.val then
    return ⟨old.val,new.val,old.property,new.property,same⟩
  else throw "changed requested meaning or retained observation"

/-- Both realizations use the same source observation, removal step and certifier. -/
abbrev Insert := {src : Buffer} → Boundary src → RequestedEffects.PathMode → Text → Except String Buffer

/-- Reuse the actual parsed middle boundary; each operation uses the SAME certifier. -/
def stepWith (insert : Insert) (before : Boundary src) (request : Option (RequestedEffects.PathMode × Text))
    (watch : InsertionContext.Watch) : Except String
    (Σ dst : Buffer, {after : Boundary dst // readBoundary dst = .ok after ∧
      Effect before after request watch}) := do
  let dst ← match request with
    | some (mode,path) => insert before mode path
    | none => PathWindowEdit.removeFirst src before true
  let after ← MonadAttach.attach (readBoundary dst)
  let effect ← certify before after.val request watch
  return ⟨dst,after.val,after.property,effect.down⟩

/-- Public entry point elects its context only from its actual source. -/
def realizeWith (insert : Insert) (src : Buffer) (request : Option (RequestedEffects.PathMode × Text)) :
    Except String {dst : Buffer // ∃ (before : Boundary src) (after : Boundary dst)
      (watch : InsertionContext.Watch), readBoundary src = .ok before ∧
      InsertionContext.watch src before = .ok watch ∧ readBoundary dst = .ok after ∧
      Effect before after request watch} := do
  let before ← MonadAttach.attach (readBoundary src)
  let watch ← MonadAttach.attach (InsertionContext.watch src before.val)
  let result ← stepWith insert before.val request watch.val
  return ⟨result.1,before.val,result.2.val,watch.val,before.property,watch.property,
    result.2.property.1,result.2.property.2⟩

/-- Same independently source-elected watch survives BOTH transformations. -/
def roundTripWith (insert : Insert) (src : Buffer) (mode : RequestedEffects.PathMode) (path : Text) :
    Except String {dst : Buffer // ∃ (before : Boundary src) (middle : Buffer)
      (mid : Boundary middle) (after : Boundary dst) (watch : InsertionContext.Watch),
      readBoundary src = .ok before ∧ InsertionContext.watch src before = .ok watch ∧
      readBoundary middle = .ok mid ∧ readBoundary dst = .ok after ∧
      Effect before mid (some (mode,path)) watch ∧ Effect mid after none watch ∧
      entries after.image = entries before.image} := do
  let before ← MonadAttach.attach (readBoundary src)
  let watch ← MonadAttach.attach (InsertionContext.watch src before.val)
  if absent : ((entries before.val.image).all fun e => !(e.tag == 15 || e.tag == 29)) = true then
    let first ← stepWith insert before.val (some (mode,path)) watch.val
    let second ← stepWith insert first.2.val none watch.val
    have restored : entries second.2.val.image = entries before.val.image := by
      rw [second.2.property.2.ordered,first.2.property.2.ordered]
      exact InsertionInverse.remove_insert mode path (entries before.val.image) absent
    return ⟨second.1,before.val,first.1,first.2.val,second.2.val,watch.val,
      before.property,watch.property,first.2.property.1,second.2.property.1,
      first.2.property.2,second.2.property.2,restored⟩
  else throw "roundtrip source must have no selected path"

private def insert : Insert := fun before mode path =>
  GapInsertion.constructReusing _ before mode path

abbrev step (before : DirectBoundary.Boundary src) := CheckedGapInsertion.stepWith insert before
abbrev realize := CheckedGapInsertion.realizeWith insert
abbrev roundTrip := CheckedGapInsertion.roundTripWith insert

end ElfDenotation.CheckedGapInsertion
