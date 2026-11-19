import PathOrderProjection
namespace ElfDenotation.ReferencePath
open Growth LocalRoles RoleCore DirectSpecification GNURoleQuery DirectBoundary

open SelectedHash Replacement.HashCapture

def symbolRows (image : Boundary src) : List RoleMeaning :=
  image.hash.symbols.map (meaning (roles image.image) image.hash.order)

def EmptyAnswers (obs : Observation) : Prop := ∀ ctx text,
  gnuQuery obs ctx text = some (.ok [])

/-- Check the actual selected empty bucket; any bloom answer gives the same no-hit result.
    No condition on historical canonical-table validation is needed. -/
def emptyAnswers (obs : Observation) : Except String (PLift (EmptyAnswers obs)) := do
  let some g := obs.gnu | throw "GNU table absent"
  if present : obs.gnu = some g then
    if shape : g.header.buckets.toNat = 1 ∧ g.header.bloomCount.toNat = 1 ∧ g.buckets = #[0] then
        return ⟨by
          intro ctx text
          have empty : (gnuTable obs.symbols.length g).lookup (names obs.symbols) (eligible obs ctx) text = .ok [] := by
            simp only [SymbolHash.GNU.lookup, gnuTable, shape.1, shape.2.1, shape.2.2]
            simp [Nat.mod_one]
          simp [gnuQuery, present, empty]⟩
    else throw "expected one empty bucket and one bloom word"
  else throw "GNU selection changed"

/-- The two moved tag values refer to selected tables. Keep the established ordered
    entry projection for every other role, the version consumers, and the elected GNU lookup. -/
def Effect (before : Boundary src) (after : Boundary dst) (mode : RequestedEffects.PathMode) (text : Text) : Prop :=
  PathOrderProjection.observe (CheckedGapInsertion.entries after.image) =
    PathOrderProjection.observe (pathMeaning (some (mode,text)) (CheckedGapInsertion.entries before.image)) ∧
  before.image.versions.map SharedFormat.Versions.NeedRecord.meaning =
    after.image.versions.map SharedFormat.Versions.NeedRecord.meaning ∧
  before.definitions.map SelectedVersionDefinitions.meaning =
    after.definitions.map SelectedVersionDefinitions.meaning ∧
  symbolRows before = symbolRows after ∧ ∀ predicate query,
    gnuQuery before.hash (context (roles before.image) predicate) query =
      gnuQuery after.hash (context (roles after.image) predicate) query

def compare (before : Boundary src) (after : Boundary dst) (mode : RequestedEffects.PathMode) (text : Text) :
    Except String (PLift (Effect before after mode text)) := do
  if entries : PathOrderProjection.observe (CheckedGapInsertion.entries after.image) =
      PathOrderProjection.observe (pathMeaning (some (mode,text)) (CheckedGapInsertion.entries before.image)) then
    if needs : before.image.versions.map SharedFormat.Versions.NeedRecord.meaning =
        after.image.versions.map SharedFormat.Versions.NeedRecord.meaning then
      if defs : before.definitions.map SelectedVersionDefinitions.meaning =
          after.definitions.map SelectedVersionDefinitions.meaning then
        if syms : symbolRows before = symbolRows after then
          let old ← emptyAnswers before.hash
          let new ← emptyAnswers after.hash
          return ⟨entries,needs,defs,syms,fun predicate query =>
            (old.down (context (roles before.image) predicate) query).trans
              (new.down (context (roles after.image) predicate) query).symm⟩
        else throw "resolved dynsym rows differ"
      else throw "version definitions differ"
    else throw "version requirements differ"
  else throw "normalized path or ordered nonpath meanings differ"

def check (src dst : Buffer) (mode : RequestedEffects.PathMode) (text : Text) :
    Except String (PLift (∃ before after, readBoundary src = .ok before ∧ readBoundary dst = .ok after ∧
      Effect before after mode text)) := do
  let before ← MonadAttach.attach (readBoundary src)
  let after ← MonadAttach.attach (readBoundary dst)
  let checked ← compare before.val after.val mode text
  return ⟨before.val,after.val,before.property,after.property,checked.down⟩
end ElfDenotation.ReferencePath
