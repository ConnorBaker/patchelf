import ShrinkMappedWindows
namespace ElfDenotation.SameRootShrink
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore NameOnly.RuntimeCore SharedDocument
open SectionVersions GapInsertion TypedGapInsertion TypedGapInsertion.ContextReads

abbrev RootSections (rows next : List Section) :=
  List.Forall₂ (fun p q => p=q ∨ field p .kind=6 ∧ field q .kind=6) rows next

theorem RootSections.filter {rs ts : List Section} (rel : RootSections rs ts) (f : Section → Bool)
    (skip : ∀ p, field p .kind = 6 → f p = false) : ts.filter f = rs.filter f := by
  induction rel with
  | nil => rfl
  | cons same rest ih =>
    rcases same with rfl|⟨a,b⟩
    · simp only [List.filter_cons,ih]
    · simp only [List.filter_cons,skip _ a,skip _ b,Bool.false_eq_true,↓reduceIte,ih]

theorem RootSections.get {rs ts : List Section} {i : Nat} (rel : RootSections rs ts)
    (old : rs[i]? = some row) (unchanged : field row .kind ≠ 6) : ts[i]? = some row := by
  obtain ⟨bound,same⟩ := List.getElem?_eq_some_iff.mp old
  have fits : i < ts.length := rel.length_eq ▸ bound
  have atRow := List.Forall₂.get rel bound fits
  simp only [List.get_eq_getElem,same] at atRow
  rcases atRow with rfl|dynamic
  · exact List.getElem?_eq_some_iff.mpr ⟨fits,rfl⟩
  · exact (unchanged dynamic.1).elim

private theorem zip_named {rs ts : List Section} (rel : RootSections rs ts) (names : List Text) :
    List.Forall₂ (fun (a b : Section × Text) => a.2=b.2 ∧ (a.1=b.1 ∨ field a.1 .kind=6 ∧ field b.1 .kind=6))
      (rs.zip names) (ts.zip names) := by
  induction rel generalizing names with
  | nil => simp
  | cons head tail ih =>
    cases names with
    | nil => simp
    | cons n ns => exact .cons ⟨rfl,head⟩ (ih ns)

theorem RootSections.got {rs ts : List Section} (rel : RootSections rs ts)
    (old : (rs.zip names).filter gotName = [(gr,name)]) (ordinary : field gr .kind ≠ 6) :
    (ts.zip names).filter gotName = [(gr,name)] := by
  have sel := List.rel_filter (p := gotName) (q := gotName)
    (fun a b h => by simp only [gotName,h.1]) (zip_named rel names)
  rw [old] at sel
  obtain ⟨pair,eq⟩ := List.length_eq_one_iff.mp (by simpa using sel.length_eq.symm)
  rw [eq] at sel ⊢
  have both := (List.forall₂_cons.mp sel).1
  cases pair with
  | mk r n =>
    have row : gr = r := both.2.resolve_right (fun x => ordinary x.1)
    exact congrArg List.singleton (Prod.ext row.symm both.1.symm)
end ElfDenotation.SameRootShrink
