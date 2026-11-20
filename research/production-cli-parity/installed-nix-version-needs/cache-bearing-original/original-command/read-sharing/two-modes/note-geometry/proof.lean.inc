theorem FullOutput.projected (q : FullOutput force src text pe dest files)
    (valid : Licensed src (q.a.f.plan.words ++ q.b.x.val) []) :
    ResolutionCache.Projection.table src (q.a.f.plan.words ++ q.b.x.val) = .ok q.b.v :=
  (ResolutionCache.Projection.view_eq q.b.enough valid).symm.trans (by simpa only [emit_join] using q.noteWords.values.1)

private theorem marked_of_ok {e : Except String α} (h : e = .ok x) : marked e = .ok ⟨x,h⟩ := by cases h; rfl
theorem withPair_note_eq (force producer src text dest file pair) :
    actualNoteContinuation force producer src text dest file pair = withPair force producer src text dest file pair := by
  unfold withPair actualNoteContinuation
  cases base : plannedOutput force producer src text.toUTF8 dest #[file] with
  | none => rfl
  | some v =>
    obtain ⟨pe,q⟩ := v
    apply bind_congr
    rintro ⟨valid⟩
    dsimp only
    rw [marked_of_ok (q.projected valid)]
    rfl
theorem sourceModePair_note_eq (q : FullOutput force src text pe dest #[file]) valid v h :
    actualNotePair q valid v h = sourceModePairAt q valid v h := by
  have same : v = q.b.v := Except.ok.inj (h.symm.trans (q.projected valid))
  unfold actualNotePair sourceModePairAt
  apply bind_congr
  intro c
  simp only [demand,same,↓reduceDIte,bind,Except.bind]
theorem actualNoteQualifier_eq (force : Bool) (producer : Phase force) (src : ByteArray) (text dest file : String) :
    actualNoteQualifier force producer src text dest file = qualifyCommand force producer src text dest file := by
  simp only [actualNoteQualifier,qualifyCommand,withPair_note_eq,sourceModePair_note_eq]
theorem originalSet_note_eq (force src text dest file) :
    actualNoteQualifier force (actualPhase force) src text dest file = originalSet force src text dest file :=
  actualNoteQualifier_eq _ _ _ _ _ _
end CacheFitImage.TwoMode
#print axioms CacheFitImage.TwoMode.originalSet_note_eq
