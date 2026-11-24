private instance : LawfulMonad Query := LawfulMonad.mk' Query
  (fun x => by
    induction x with
    | done x => rfl
    | bytes a k ih => exact congrArg (Query.bytes a) (funext ih))
  (fun _ _ => rfl)
  (fun q f g => by
    induction q with
    | done a => rfl
    | bytes a k ih => exact congrArg (Query.bytes a) (funext ih))

theorem sameQuery (tables : Section.Table × Section.Table) :
    geometryQuery tables = factored tables := by
  rcases tables with ⟨⟨pht,ps⟩,sht,ss⟩
  simp only [geometryQuery,factored,geometryOwners,geometryLoad,bind_assoc,pure_bind]
  congr 1; funext head; congr 1; funext dyn; split <;> rename_i h <;> simp only [h,bind_assoc] <;> try rfl
  congr 1; funext program; split <;> simp only [bind_assoc,pure_bind] <;> rfl
end NeededGeometry
