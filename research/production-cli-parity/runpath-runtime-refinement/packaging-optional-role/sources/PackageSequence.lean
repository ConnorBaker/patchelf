import RehomeVersionSequence
namespace ElfDenotation.PackageVersions
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat TypedGapInsertion
open UsefulConstruction GapInsertion VersionWindowReplay RelocationNames RuntimeSymbolBindings DirectBoundary
open NameOnly.RuntimeCore NamedSectionTable SharedDocument
local instance : QueryPolicy := aarch64Names
variable {policy : InsertionContext.WatchPolicy}

def sourceSequenceFor (policy : InsertionContext.WatchPolicy) (src : Buffer) (text : Text) : Except String (SequencePlacementFor policy src text) :=
  (prepareSequenceFor policy src text).map Prod.fst

def removalBudget (p : SequencePlacementFor policy src text) (data : Data) : Bool :=
  let c := sourcePlacement_iff.mp p.placement
  safe (ofBoundary p.before) (movedData (poolWindow (versionLocations c).2) data)
    [((versionLocations c).1.offset,requestedDynamicSize p.before .runpath text-16)]

/-- Every field concerns the source reader or planned numerical data. -/
structure PkgRehomeReadyFor (policy : InsertionContext.WatchPolicy) (src : Buffer) (text : Text)
    (extra : SequencePlacementFor policy src text → Bool := fun _ => true) where
  placement : SequencePlacementFor policy src text
  permitted : extra placement = true
  selected : sourceSequenceFor policy src text = .ok placement
  data : Data
  captured : captureAt src (ofBoundary placement.before) = .ok data
  need : available (sourcePlacement_iff.mp placement.placement) .need = true
  definitions : available (sourcePlacement_iff.mp placement.placement) .definition = true
  removal : removalBudget placement data = true

def preparePackageSequenceFor (policy : InsertionContext.WatchPolicy) (src : Buffer) (text : Text)
    (extra : SequencePlacementFor policy src text → Bool) :
    Except String (PkgRehomeReadyFor policy src text extra × PLift (RehomeAndRemoveFor policy src text)) := do
  let ⟨(p,old),h⟩ ← MonadAttach.attach (prepareSequenceFor policy src text)
  have pickedRaw : prepareSequenceFor policy src text = .ok (p,old) := h
  let ⟨data,read⟩ ← MonadAttach.attach (captureAt src (ofBoundary p.before))
  let c := sourcePlacement_iff.mp p.placement
  if good : extra p then
   if hsafe : available c .need && available c .definition && removalBudget p data then
     have picked : sourceSequenceFor policy src text = .ok p := by simp [sourceSequenceFor,pickedRaw,Except.map]
     have resources := Bool.and_eq_true_iff.mp hsafe
     let pair := Bool.and_eq_true_iff.mp resources.1
     return (⟨p,good,picked,data,read,pair.1,pair.2,resources.2⟩,old)
   else throw "GNU version placement or reopened removal overlaps elected requirements"
  else throw "rehome violates the additional elected observation profile"

def qualifyPackageSequenceFor (policy : InsertionContext.WatchPolicy) (src : Buffer) (text : Text)
    (extra : SequencePlacementFor policy src text → Bool := fun _ => true) := (preparePackageSequenceFor policy src text extra).map Prod.fst

def runPackageSequenceFor (policy : InsertionContext.WatchPolicy) (src : Buffer) (text : Text)
    (extra : SequencePlacementFor policy src text → Bool := fun _ => true) : Except String (SequenceFor policy src text) := do
  let p ← preparePackageSequenceFor policy src text extra
  runPreparedFor policy src text p.2.down

private theorem prepared {extra : SequencePlacementFor policy src text → Bool} (a : PkgRehomeReadyFor policy src text extra) :
    ∃ old, prepareSequenceFor policy src text = .ok (a.placement,old) ∧
      preparePackageSequenceFor policy src text extra = .ok (a,old) := by
  rcases a with ⟨p,go,selected,data,read,n,d,b⟩
  cases h : prepareSequenceFor policy src text with
  | error err => simp [sourceSequenceFor,h,Except.map] at selected
  | ok pair =>
    obtain ⟨p',old⟩ := pair
    simp [sourceSequenceFor,h,Except.map] at selected
    subst p'
    exact ⟨old,rfl,by simp [preparePackageSequenceFor,SharedLoadGeometry.attach_ok _ h,
      SharedLoadGeometry.attach_ok _ read,go,n,d,b,Bind.bind,Except.bind,Pure.pure,Except.pure]⟩

theorem package_sequence_useful {extra : SequencePlacementFor policy src text → Bool} (a : PkgRehomeReadyFor policy src text extra) :
    ∃ result, runPackageSequenceFor policy src text extra = .ok result ∧ runSequenceFor policy src text = .ok result ∧
      observe src = .ok (dataMeaning a.data) ∧ observe result.middle = .ok (dataMeaning a.data) ∧
      observe result.output = .ok (dataMeaning a.data) := by
  obtain ⟨old,found,qualified⟩ := prepared a
  have simpler : qualifySequenceFor policy src text = .ok old := by simp [qualifySequenceFor,found,Except.map]
  obtain ⟨result,ran⟩ := sequence_admitted simpler
  have same : runPackageSequenceFor policy src text extra = runSequenceFor policy src text := by
    simp [runPackageSequenceFor,runSequenceFor,qualified,simpler,Bind.bind,Except.bind]
  exact ⟨result,same.trans ran,ran,sequence_versions a.placement.placement a.placement.useful
    a.placement.geometry a.placement.symbols a.data a.captured a.need a.definitions a.removal result⟩
theorem package_sequence_sound {extra : SequencePlacementFor policy src text → Bool}
    (ran : runPackageSequenceFor policy src text extra = .ok result) :
    ∃ a : PkgRehomeReadyFor policy src text extra, qualifyPackageSequenceFor policy src text extra = .ok a ∧
      observe src = .ok (dataMeaning a.data) ∧ observe result.middle = .ok (dataMeaning a.data) ∧
      observe result.output = .ok (dataMeaning a.data) := by
  cases h : preparePackageSequenceFor policy src text extra with
  | error err => simp [runPackageSequenceFor,h,Bind.bind,Except.bind] at ran
  | ok pair =>
    obtain ⟨a,_⟩ := pair
    obtain ⟨r,yes,_,kept⟩ := package_sequence_useful a
    cases Except.ok.inj (yes.symm.trans ran)
    exact ⟨a,by simp [qualifyPackageSequenceFor,h,Except.map],kept⟩

-- Historical adjacent-watch entry points retain the optional callback argument.
abbrev sourceSequence (src : Buffer) (text : Text) := sourceSequenceFor .adjacent src text
abbrev PkgRehomeReady (src : Buffer) (text : Text)
    (extra : SequencePlacement src text → Bool := fun _ => true) :=
  PkgRehomeReadyFor .adjacent src text extra
abbrev preparePackageSequence (src : Buffer) (text : Text)
    (extra : SequencePlacement src text → Bool) := preparePackageSequenceFor .adjacent src text extra
abbrev qualifyPackageSequence (src : Buffer) (text : Text)
    (extra : SequencePlacement src text → Bool := fun _ => true) :=
  qualifyPackageSequenceFor .adjacent src text extra
abbrev runPackageSequence (src : Buffer) (text : Text)
    (extra : SequencePlacement src text → Bool := fun _ => true) :=
  runPackageSequenceFor .adjacent src text extra

end ElfDenotation.PackageVersions
