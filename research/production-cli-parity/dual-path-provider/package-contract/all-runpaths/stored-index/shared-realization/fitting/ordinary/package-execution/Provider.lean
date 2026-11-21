import Stored

namespace PackageRpath.Stored
open RetagPackage

theorem tagRows (xs : List (Nat × α)) (v : α → α) (tag : Nat) (a : tag ≠ 15) (b : tag ≠ 29) :
    (editRows v xs).1.filter (fun r => r.1 == tag) = xs.filter (fun r => r.1 == tag) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨t,i⟩ := x
    by_cases h : t=15 <;> by_cases j : t=29 <;> subst_vars <;>
      simp_all [editRows,placeWith,path,List.filter_cons,beq_iff_eq,Ne.symm]

/-- The source NEEDED occurrence and the requested search path determine the
    emitted provider in its reached process context, including an absent occurrence. -/
theorem Effect.provider (e : Effect src w out keep) (c : Context Dir Obj) (i : Nat) :
    (read out).map (c.provider i) = (read src).map (fun rs =>
      ((rs.filter (·.1 == 1))[i]?).map (fun r => c.searchName r.2 #[(15,w)])) := by
  obtain ⟨before, _, original, _, fresh, _, active, _⟩ := e.reads
  have same : ((rowsFor w before.toList).1.toArray.filter (·.1 == 1)) =
      before.filter (·.1 == 1) := by
    rw [List.filter_toArray,tagRows _ _ 1 (by decide) (by decide)]
    rw [← List.filter_toArray,Array.toArray_toList]
  have dirs := SelectedPath.sameSearch _ #[(15,w)] (active.trans (by rfl)) c.expand c.env c.fallback
  simp only [fresh,original,Except.map,Context.provider,same,Context.searchName,dirs]

theorem Effect.resident (e : Effect src w out keep) (c : Context Dir Obj)
    (original : read src = .ok before) (ordinal : (before.filter (·.1 == 1))[i]? = some (1,raw))
    (loaded : c.resident (c.expandName raw) = some obj) :
    (read out).map (c.provider i) = .ok (some (some obj)) := by
  rw [e.provider c i,original]
  simp [Except.map,ordinal,Context.searchName,loaded]

/-- Only earlier directories in the requested RPATH must miss a fresh name. -/
theorem Effect.firstHit (e : Effect src w out keep) (c : Context Dir Obj)
    (original : read src = .ok before) (ordinal : (before.filter (·.1 == 1))[i]? = some (1,raw))
    (fresh : c.resident (c.expandName raw) = none) (simple : 47 ∉ (c.expandName raw).data)
    (hit : ∃ pre d post, c.expand w = pre ++ d :: post ∧ c.lookup (c.expandName raw) d = some obj ∧
      ∀ x ∈ pre, c.lookup (c.expandName raw) x = none) :
    (read out).map (c.provider i) = .ok (some (some obj)) := by
  have first := List.findSome?_eq_some_iff.mpr hit
  have active : SelectedPath.active #[(15,w)] = some (15,w) := rfl
  rw [e.provider c i,original]
  simp [Except.map,ordinal,Context.searchName,fresh,simple,SelectedPath.search,
    active,List.findSome?_append,first]

#print axioms tagRows
#print axioms Effect.resident
#print axioms Effect.provider
#print axioms Effect.firstHit
end PackageRpath.Stored
