import Editor.SearchPath
import ElfTheory.Removal
open Editor.SearchPath

namespace ElfTheory.PathOperation
private abbrev Bytes := ByteArray
private def silent (_ : Bytes) : Option Bool := none

private theorem visit_quiet [Monad m] [LawfulMonad m] (probe : Bytes → m Bool)
    (ns ns' : List Bytes) (ds : Array Bytes) (prefs : List Bytes) (d : Bytes)
    (he : ns.isEmpty = ns'.isEmpty) {v : Selection}
    (ok : visit silent prefs none (ns,ds) d = some v) :
    v.1 = ns ∧ visit probe prefs none (ns',ds) d = pure (ns',v.2) := by
  dsimp only [visit] at ok ⊢
  split at ok
  · rename_i cond
    simp [cond] at ok ⊢
    subst v; simp
  · rename_i cond
    simp only [cond] at *
    split at ok
    · rename_i allowed
      simp [allowed] at ok ⊢
      cases ns with
      | nil =>
        cases ns' <;> simp_all [List.filterM,List.filterAuxM]
        subst v; simp
      | cons n ns => simp [List.filterM,List.filterAuxM,silent,bind,Option.bind] at ok
    · rename_i excluded
      simp [excluded] at ok ⊢
      subst v; simp

private theorem fold_quiet [Monad m] [LawfulMonad m] (probe : Bytes → m Bool)
    (ns ns' prefs dirs : List Bytes) (ds : Array Bytes) (he : ns.isEmpty = ns'.isEmpty) {v : Selection}
    (ok : dirs.foldlM (visit silent prefs none) (ns,ds) = some v) :
    v.1 = ns ∧ dirs.foldlM (visit probe prefs none) (ns',ds) = pure (ns',v.2) := by
  induction dirs generalizing ds with
  | nil => simp at ok; subst v; simp
  | cons d dirs ih =>
    simp only [List.foldlM_cons] at *
    cases first : visit silent prefs none (ns,ds) d with
    | none => simp [first] at ok
    | some s =>
      have ⟨fixed,next⟩ := visit_quiet probe ns ns' ds prefs d he first
      obtain ⟨ns1,ds1⟩ := s
      cases fixed
      simp [first] at ok
      simpa only [next,pure_bind] using ih ds1 ok

/-- When SHRINK returns without any available file lookup, every lawful probe yields
    the same result for any other roster that agrees on whether any import is present. -/
theorem without_probes [Monad m] [LawfulMonad m] (probe : ByteArray → m Bool)
    (path : ByteArray) (ns ns' prefs : List ByteArray) (he : ns.isEmpty = ns'.isEmpty)
    (ok : shrink (fun _ => none) path ns prefs = some target) :
    shrink probe path ns' prefs = pure target := by
  change shrink silent path ns prefs = some target at ok
  unfold shrink shrinkDirs at ok ⊢
  cases trace : (components path prefs.isEmpty).foldlM (visit silent prefs none) (ns,#[]) with
  | none => simp [trace] at ok
  | some s =>
    have result := (fold_quiet probe ns ns' prefs _ #[] he trace).2
    simp [trace] at ok
    simp [result,← ok]

private theorem roster_empty (ids : List Nat) {tables ns : List Bytes} {nsAll : List (List Bytes)}
    (read : tables.mapM (fun t => ids.mapM (Indirect.spelling t)) = some nsAll) (mem : ns ∈ nsAll) :
    ns.isEmpty = ids.isEmpty := by
  induction tables generalizing nsAll with
  | nil => simp_all
  | cons t ts ih =>
    simp only [List.mapM_cons,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at read
    obtain ⟨row,r,more,rs,rfl⟩ := read
    rcases List.mem_cons.mp mem with eq | rest
    · subst ns
      cases ids with
      | nil => simp_all
      | cons i tail =>
        simp only [List.mapM_cons,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at r
        obtain ⟨_,_,_,_,rfl⟩ := r
        rfl
    · exact ih rs rest

theorem original_without_probes [Monad m] [LawfulMonad m] (probe : ByteArray → m Bool)
    (o : Removal.Original src anyFormat) (named : ns ∈ o.lines) (linked : other ∈ o.lines)
    (ok : shrink (fun _ => none) path ns prefs = some target) :
    shrink probe path other prefs = pure target :=
  without_probes probe _ _ _ _ ((roster_empty _ o.nameRead named).trans (roster_empty _ o.nameRead linked).symm) ok

end ElfTheory.PathOperation
