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

structure Effect (before : Boundary src) (after : Boundary dst)
    (request : Option (RequestedEffects.PathMode × Text)) (watch : InsertionContext.Watch) : Prop where
  ordered : entries after.image = DirectSpecification.pathMeaning request (entries before.image)
  needs : before.image.versions.map SharedFormat.Versions.NeedRecord.meaning =
    after.image.versions.map SharedFormat.Versions.NeedRecord.meaning
  definitions : before.definitions.map SelectedVersionDefinitions.meaning =
    after.definitions.map SelectedVersionDefinitions.meaning
  lookup : GNURoleQuery.certificate before.hash after.hash (GNURoleQuery.roles before.image)
    (GNURoleQuery.roles after.image) = true
  size : src.size = dst.size
  retained : ∃ v, InsertionContext.observe src before watch = .ok v ∧
    InsertionContext.observe dst after watch = .ok v

theorem Effect.allQueries (effect : Effect before after request watch)
    (predicate : Nat → GNURoleQuery.RoleMeaning → Bool) (query : List UInt8) :
    SelectedHash.gnuQuery before.hash (GNURoleQuery.context (GNURoleQuery.roles before.image) predicate) query =
    SelectedHash.gnuQuery after.hash (GNURoleQuery.context (GNURoleQuery.roles after.image) predicate) query :=
  GNURoleQuery.all_actual_queries effect.lookup predicate query

def certify (before : Boundary src) (after : Boundary dst)
    (request : Option (RequestedEffects.PathMode × Text)) (watch : InsertionContext.Watch) : Except String (PLift (Effect before after request watch)) := do
  let old ← MonadAttach.attach (InsertionContext.observe src before watch)
  let new ← MonadAttach.attach (InsertionContext.observe dst after watch)
  if h : entries after.image = DirectSpecification.pathMeaning request (entries before.image) ∧
      before.image.versions.map SharedFormat.Versions.NeedRecord.meaning =
        after.image.versions.map SharedFormat.Versions.NeedRecord.meaning ∧
      before.definitions.map SelectedVersionDefinitions.meaning =
        after.definitions.map SelectedVersionDefinitions.meaning ∧
      GNURoleQuery.certificate before.hash after.hash (GNURoleQuery.roles before.image)
        (GNURoleQuery.roles after.image) = true ∧ src.size = dst.size ∧ old.val = new.val then
    return ⟨by
      obtain ⟨ordered,needs,defs,lookup,size,same⟩ := h
      exact ⟨ordered,needs,defs,lookup,size,old.val,old.property,
        same ▸ new.property⟩⟩
  else throw "changed ordered request, version records, GNU lookup, file size or elected context"

/-- Reuse the actual parsed middle boundary; each operation uses the SAME certifier. -/
def step (before : Boundary src) (request : Option (RequestedEffects.PathMode × Text))
    (watch : InsertionContext.Watch) : Except String
    (Σ dst : Buffer, {after : Boundary dst // readBoundary dst = .ok after ∧
      Effect before after request watch}) := do
  let dst ← match request with
    | some (mode,path) => GapInsertion.construct src before mode path
    | none => PathWindowEdit.removeFirst src before true
  let after ← MonadAttach.attach (readBoundary dst)
  let effect ← certify before after.val request watch
  return ⟨dst,after.val,after.property,effect.down⟩

/-- Public entry point elects its context only from its actual source. -/
def realize (src : Buffer) (request : Option (RequestedEffects.PathMode × Text)) :
    Except String {dst : Buffer // ∃ (before : Boundary src) (after : Boundary dst)
      (watch : InsertionContext.Watch), readBoundary src = .ok before ∧
      InsertionContext.watch src before = .ok watch ∧ readBoundary dst = .ok after ∧
      Effect before after request watch} := do
  let before ← MonadAttach.attach (readBoundary src)
  let watch ← MonadAttach.attach (InsertionContext.watch src before.val)
  let result ← step before.val request watch.val
  return ⟨result.1,before.val,result.2.val,watch.val,before.property,watch.property,
    result.2.property.1,result.2.property.2⟩

/-- Same independently source-elected watch survives BOTH transformations. -/
def roundTrip (src : Buffer) (mode : RequestedEffects.PathMode) (path : Text) :
    Except String {dst : Buffer // ∃ (before : Boundary src) (middle : Buffer)
      (mid : Boundary middle) (after : Boundary dst) (watch : InsertionContext.Watch),
      readBoundary src = .ok before ∧ InsertionContext.watch src before = .ok watch ∧
      readBoundary middle = .ok mid ∧ readBoundary dst = .ok after ∧
      Effect before mid (some (mode,path)) watch ∧ Effect mid after none watch ∧
      entries after.image = entries before.image} := do
  let before ← MonadAttach.attach (readBoundary src)
  let watch ← MonadAttach.attach (InsertionContext.watch src before.val)
  if absent : ((entries before.val.image).all fun e => !(e.tag == 15 || e.tag == 29)) = true then
    let first ← step before.val (some (mode,path)) watch.val
    let second ← step first.2.val none watch.val
    have restored : entries second.2.val.image = entries before.val.image := by
      rw [second.2.property.2.ordered,first.2.property.2.ordered]
      exact InsertionInverse.remove_insert mode path (entries before.val.image) absent
    return ⟨second.1,before.val,first.1,first.2.val,second.2.val,watch.val,
      before.property,watch.property,first.2.property.1,second.2.property.1,
      first.2.property.2,second.2.property.2,restored⟩
  else throw "roundtrip source must have no selected path"

end ElfDenotation.CheckedGapInsertion
