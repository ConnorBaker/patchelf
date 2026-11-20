/-- The inserted mode and text, the ordered nonpath observations, and the declared names.
    Values are elected for each file by the same supplied executable reader. -/
def InsertPathEffect (observe : File → Except Error ((List Ref × Kept) × Names))
    (src dst : File) (requested : Ref) : Prop :=
  ∃ kept names, observe src = .ok (([],kept),names) ∧
    observe dst = .ok (([requested],kept),names)
