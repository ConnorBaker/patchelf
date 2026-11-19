import CheckedGapInsertion
namespace ElfDenotation.CheckedGapInsertion
open Growth LocalRoles RoleCore DirectBoundary

private theorem pure_ok (a : α) : (pure a : Except ε α) = .ok a := rfl

private theorem ok_bind (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a := rfl

private theorem ok_map (a : α) (f : α → β) : f <$> (Except.ok a : Except ε α) = .ok (f a) := rfl

private theorem attach_ok {x : Except ε α} {a : α} (h : x = .ok a) :
    MonadAttach.attach x = .ok ⟨a, h⟩ := by
  subst x
  rfl

/-- Local interpretation assembly, not a source-applicability predicate. -/
theorem meaning_success (before : Boundary source) (watch : InsertionContext.Watch)
    (context : InsertionContext.Observation)
    (gnu : {v : GNURoleQuery.View // GNURoleQuery.Answers before.hash (GNURoleQuery.roles before.image) v})
    (aligned : alignedImage before.image = true)
    (contextRead : InsertionContext.observe source before watch = .ok context)
    (gnuRead : GNURoleQuery.observe before.hash (GNURoleQuery.roles before.image) = .ok gnu) :
    ∃ view, meaning before watch = .ok view ∧ view.val =
      ⟨entries before.image, before.image.versions.map SharedFormat.Versions.NeedRecord.meaning,
        before.definitions.map SelectedVersionDefinitions.meaning, gnu.val, source.size, context⟩ := by
  unfold meaning
  simp only [require, aligned, ite_true, pure_ok, ok_bind, contextRead, gnuRead]
  exact ⟨_, rfl, rfl⟩

/-- All target observations here are intermediate results to be derived by construction. -/
theorem effect_of_observations (before : Boundary source) (after : Boundary target)
    (request : Option (RequestedEffects.PathMode × Text)) (watch : InsertionContext.Watch)
    (context : InsertionContext.Observation)
    (oldGNU : {v : GNURoleQuery.View // GNURoleQuery.Answers before.hash (GNURoleQuery.roles before.image) v})
    (newGNU : {v : GNURoleQuery.View // GNURoleQuery.Answers after.hash (GNURoleQuery.roles after.image) v})
    (oldAligned : alignedImage before.image = true) (newAligned : alignedImage after.image = true)
    (oldContext : InsertionContext.observe source before watch = .ok context)
    (newContext : InsertionContext.observe target after watch = .ok context)
    (oldHash : GNURoleQuery.observe before.hash (GNURoleQuery.roles before.image) = .ok oldGNU)
    (newHash : GNURoleQuery.observe after.hash (GNURoleQuery.roles after.image) = .ok newGNU)
    (ordered : entries after.image = DirectSpecification.pathMeaning request (entries before.image))
    (needs : after.image.versions.map SharedFormat.Versions.NeedRecord.meaning =
      before.image.versions.map SharedFormat.Versions.NeedRecord.meaning)
    (definitions : after.definitions.map SelectedVersionDefinitions.meaning =
      before.definitions.map SelectedVersionDefinitions.meaning)
    (gnu : newGNU.val = oldGNU.val) (size : target.size = source.size) :
    Effect before after request watch := by
  obtain ⟨old, oldEq, oldValue⟩ := meaning_success before watch context oldGNU oldAligned oldContext oldHash
  obtain ⟨new, newEq, newValue⟩ := meaning_success after watch context newGNU newAligned newContext newHash
  refine ⟨old, new, oldEq, newEq, ?_⟩
  rw [oldValue, newValue]
  simp only [applyRequest]
  congr 1

theorem certify_success (effect : Effect before after request watch) :
    ∃ certificate, certify before after request watch = .ok certificate := by
  obtain ⟨old, new, oldEq, newEq, same⟩ := effect
  unfold certify
  simp only [attach_ok oldEq, attach_ok newEq]
  change ∃ certificate, (if _ : new.val = applyRequest request old.val then Except.ok _ else Except.error _) = .ok certificate
  simp only [same, dite_true]
  exact ⟨⟨⟨old, new, oldEq, newEq, same⟩⟩, trivial⟩

/-- Checker completeness; callers must independently derive the effect. -/
theorem stepWith_success (insert : Insert) (before : Boundary src)
    (request : Option (RequestedEffects.PathMode × Text)) (watch : InsertionContext.Watch)
    (target : Buffer) (after : Boundary target)
    (built : (match request with
      | some (mode,path) => insert before mode path
      | none => PathWindowEdit.removeFirst src before true) = .ok target)
    (read : readBoundary target = .ok after)
    (effect : Effect before after request watch) :
    ∃ result, stepWith insert before request watch = .ok result ∧ result.1 = target := by
  obtain ⟨certificate, certified⟩ := certify_success effect
  have observed : (fun result => result.1) <$> stepWith insert before request watch = .ok target := by
    cases request with
    | none => simp only [stepWith, built, ok_bind, attach_ok read, certified, pure_ok, ok_map]
    | some value =>
      obtain ⟨mode,path⟩ := value
      simp only [stepWith, built, ok_bind, attach_ok read, certified, pure_ok, ok_map]
  cases h : stepWith insert before request watch with
  | error error => simp [h] at observed
  | ok result => exact ⟨result, rfl, Except.ok.inj (by simpa only [h, ok_map] using observed)⟩

theorem realizeWith_success (insert : Insert) (src : Buffer)
    (before : Boundary src) (watch : InsertionContext.Watch)
    (request : Option (RequestedEffects.PathMode × Text))
    (sourceRead : readBoundary src = .ok before)
    (sourceWatch : InsertionContext.watch src before = .ok watch)
    (target : Buffer) (after : Boundary target)
    (built : (match request with
      | some (mode,path) => insert before mode path
      | none => PathWindowEdit.removeFirst src before true) = .ok target)
    (read : readBoundary target = .ok after)
    (effect : Effect before after request watch) :
    ∃ result, realizeWith insert src request = .ok result ∧ result.val = target := by
  obtain ⟨result, resultEq, targetEq⟩ := stepWith_success insert before request watch target after built read effect
  have observed : Subtype.val <$> realizeWith insert src request = .ok target := by
    unfold realizeWith
    simp only [map_bind, map_pure]
    rw [attach_ok sourceRead]
    simp only [ok_bind]
    rw [attach_ok sourceWatch]
    simp only [ok_bind, resultEq, pure_ok]
    exact congrArg (Except.ok (ε := String)) targetEq
  cases h : realizeWith insert src request with
  | error error => simp [h] at observed
  | ok result => exact ⟨result, rfl, Except.ok.inj (by simpa only [h, ok_map] using observed)⟩

end ElfDenotation.CheckedGapInsertion
