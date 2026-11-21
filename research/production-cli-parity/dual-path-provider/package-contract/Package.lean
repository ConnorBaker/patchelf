import SearchPolicy

namespace ElfDenotation

/-- The package context reports canonical relative paths for private providers
    and distinguishes external paths, even when their bytes are identical. -/
inductive Provider where
  | localFile (relative : PathBytes)
  | externalFile (absolute : PathBytes)

/-- A direct NEEDED name reaches a private provider through a search component
    of the edited RUNPATH. Only the prefix up to its first success matters. -/
def PrivateHit (ctx : SearchContext Provider) (rules : SearchRules)
    (path name relative : PathBytes) : Prop :=
  let q := prepareQuery rules ctx path name
  q.direct = false ∧
    (∀ directory ∈ q.before, ctx.lookup directory q.name = none) ∧
    ∃ earlier directory later, q.directories = earlier ++ directory :: later ∧
      ctx.lookup directory q.name = some (.localFile relative) ∧
      ∀ d ∈ earlier, ctx.lookup d q.name = none

theorem privateHit_query (h : PrivateHit ctx rules path name relative) :
    queryUsing rules ctx path name = some (.localFile relative) := by
  obtain ⟨ordinary, before, first⟩ := h
  simp only [queryUsing, interpretQuery, ordinary, Bool.false_eq_true, ↓reduceIte]
  rw [List.findSome?_eq_none_iff.mpr before,
      show walkDirectories ctx _ _ = _ from List.findSome?_eq_some_iff.mpr first]
  rfl

/-- Select the original NEEDED occurrence being promised. Other dependencies
    can be external or unresolved. At either installation root the same relative
    target gives the required observation at this position in the actual edit. -/
theorem packageOccurrence_execute (file : File n) (p : Plan file) (rules : SearchRules)
    (ctx : SearchContext Provider) (i : Nat) (name relative : PathBytes)
    (original : p.source.needed[i]? = some name)
    (hit : PrivateHit ctx rules p.request.data name relative) :
    (dependencyQueriesUsing (execute file p) rules ctx).map (fun results => results[i]?) =
      .ok (some (some (.localFile relative))) := by
  simp [dependencyQueriesUsing_execute, List.getElem?_map, original, privateHit_query hit,
    Except.map]

#print axioms privateHit_query
#print axioms packageOccurrence_execute

end ElfDenotation
