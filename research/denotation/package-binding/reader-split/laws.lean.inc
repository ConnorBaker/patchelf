example (xs : List α) (why : String) : Dynamic.single xs why = Before.unique xs why := rfl
example (ps : Array Entry) (target : Area) : Dynamic.mappedFile ps target = Before.mapped ps target := rfl
example (f : Format) (bytes : ByteArray) (i : Nat) : Dynamic.cellAt f bytes i = Before.cellAt f bytes i := rfl
theorem scan_eq (f : Format) (bytes : ByteArray) (n i : Nat) (acc : List Dynamic.WordRow) (strict : Bool) :
    Dynamic.scanWords f bytes n i acc strict = Before.scanWords f bytes n i acc strict := by
  induction n generalizing i acc with
  | zero => rfl
  | succ n ih =>
    simp only [Dynamic.scanWords, Before.scanWords, show Before.cellAt f bytes i = Dynamic.cellAt f bytes i from rfl]
    cases h : Dynamic.cellAt f bytes i with
    | error e => rfl
    | ok cell =>
      dsimp only [bind, Except.bind]
      split
      · rfl
      · exact ih _ _
example (f : Format) (bytes : ByteArray) : Dynamic.wordsIn f bytes = Before.wordsIn f bytes := by
  unfold Dynamic.wordsIn Before.wordsIn
  simp only [scan_eq]
  rfl
