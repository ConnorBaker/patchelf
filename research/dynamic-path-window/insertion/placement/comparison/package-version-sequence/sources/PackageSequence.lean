import RehomeVersionSequence
namespace ElfDenotation.PackageVersions
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat TypedGapInsertion
open UsefulConstruction GapInsertion VersionWindowReplay RelocationNames RuntimeSymbolBindings DirectBoundary
open NameOnly.RuntimeCore NamedSectionTable SharedDocument
local instance : QueryPolicy := aarch64Names

def sourceSequence (src : Buffer) (text : Text) : Except String (SequencePlacement src text) :=
  (prepareSequence src text).map Prod.fst

def removalBudget (p : SequencePlacement src text) (data : Data) : Bool :=
  let c := sourcePlacement_iff.mp p.placement
  safe (ofBoundary p.before) (movedData (poolWindow (versionLocations c).2) data)
    [((versionLocations c).1.offset,requestedDynamicSize p.before .runpath text-16)]

/-- Every field concerns the source reader or planned numerical data. -/
structure PkgRehomeReady (src : Buffer) (text : Text)
    (extra : SequencePlacement src text → Bool := fun _ => true) where
  placement : SequencePlacement src text
  permitted : extra placement = true
  selected : sourceSequence src text = .ok placement
  data : Data
  captured : captureAt src (ofBoundary placement.before) = .ok data
  need : available (sourcePlacement_iff.mp placement.placement) .need = true
  definitions : available (sourcePlacement_iff.mp placement.placement) .definition = true
  removal : removalBudget placement data = true

def preparePackageSequence (src : Buffer) (text : Text)
    (extra : SequencePlacement src text → Bool) :
    Except String (PkgRehomeReady src text extra × PLift (RehomeAndRemove src text)) := do
  let ⟨(p,old),h⟩ ← MonadAttach.attach (prepareSequence src text)
  have pickedRaw : prepareSequence src text = .ok (p,old) := h
  let ⟨data,read⟩ ← MonadAttach.attach (captureAt src (ofBoundary p.before))
  let c := sourcePlacement_iff.mp p.placement
  if good : extra p then
   if hsafe : available c .need && available c .definition && removalBudget p data then
     have picked : sourceSequence src text = .ok p := by simp [sourceSequence,pickedRaw,Except.map]
     have resources := Bool.and_eq_true_iff.mp hsafe
     let pair := Bool.and_eq_true_iff.mp resources.1
     return (⟨p,good,picked,data,read,pair.1,pair.2,resources.2⟩,old)
   else throw "GNU version placement or reopened removal overlaps elected requirements"
  else throw "rehome violates the additional elected observation profile"

def qualifyPackageSequence (src : Buffer) (text : Text)
    (extra : SequencePlacement src text → Bool := fun _ => true) := (preparePackageSequence src text extra).map Prod.fst

def runPackageSequence (src : Buffer) (text : Text)
    (extra : SequencePlacement src text → Bool := fun _ => true) : Except String (Sequence src text) := do
  let p ← preparePackageSequence src text extra
  runPrepared src text p.2.down

private theorem prepared {extra : SequencePlacement src text → Bool} (a : PkgRehomeReady src text extra) :
    ∃ old, prepareSequence src text = .ok (a.placement,old) ∧
      preparePackageSequence src text extra = .ok (a,old) := by
  rcases a with ⟨p,go,selected,data,read,n,d,b⟩
  cases h : prepareSequence src text with
  | error err => simp [sourceSequence,h,Except.map] at selected
  | ok pair =>
    obtain ⟨p',old⟩ := pair
    simp [sourceSequence,h,Except.map] at selected
    subst p'
    exact ⟨old,rfl,by simp [preparePackageSequence,SharedLoadGeometry.attach_ok _ h,
      SharedLoadGeometry.attach_ok _ read,go,n,d,b,Bind.bind,Except.bind,Pure.pure,Except.pure]⟩

theorem package_sequence_useful {extra : SequencePlacement src text → Bool} (a : PkgRehomeReady src text extra) :
    ∃ result, runPackageSequence src text extra = .ok result ∧ runSequence src text = .ok result ∧
      observe src = .ok (dataMeaning a.data) ∧ observe result.middle = .ok (dataMeaning a.data) ∧
      observe result.output = .ok (dataMeaning a.data) := by
  obtain ⟨old,found,qualified⟩ := prepared a
  have simpler : qualifySequence src text = .ok old := by simp [qualifySequence,found,Except.map]
  obtain ⟨result,ran⟩ := sequence_admitted simpler
  have same : runPackageSequence src text extra = runSequence src text := by
    simp [runPackageSequence,runSequence,qualified,simpler,Bind.bind,Except.bind]
  exact ⟨result,same.trans ran,ran,sequence_versions a.placement.placement a.placement.useful
    a.placement.geometry a.placement.symbols a.data a.captured a.need a.definitions a.removal result⟩
theorem package_sequence_sound {extra : SequencePlacement src text → Bool}
    (ran : runPackageSequence src text extra = .ok result) :
    ∃ a : PkgRehomeReady src text extra, qualifyPackageSequence src text extra = .ok a ∧
      observe src = .ok (dataMeaning a.data) ∧ observe result.middle = .ok (dataMeaning a.data) ∧
      observe result.output = .ok (dataMeaning a.data) := by
  cases h : preparePackageSequence src text extra with
  | error err => simp [runPackageSequence,h,Bind.bind,Except.bind] at ran
  | ok pair =>
    obtain ⟨a,_⟩ := pair
    obtain ⟨r,yes,_,kept⟩ := package_sequence_useful a
    cases Except.ok.inj (yes.symm.trans ran)
    exact ⟨a,by simp [qualifyPackageSequence,h,Except.map],kept⟩

end ElfDenotation.PackageVersions
