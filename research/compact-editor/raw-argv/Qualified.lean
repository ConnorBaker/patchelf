import Main

private theorem decoded (args : List String) :
    (args.map String.toUTF8).mapM String.fromUTF8? = some args := by
  induction args with
  | nil => rfl
  | cons s tail ih =>
    have hs : String.fromUTF8? s.toUTF8 = some s := by
      simp [String.fromUTF8?, s.isValidUTF8]
    simp only [List.map_cons, List.mapM_cons, hs, ih]; rfl

theorem qualified_text (args : List String) :
    qualified (args.map String.toUTF8) = main args := by rw [qualified, decoded]

#print axioms qualified_text
