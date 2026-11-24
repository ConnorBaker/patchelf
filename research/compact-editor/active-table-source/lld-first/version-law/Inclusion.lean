import Editor.Versions
open Editor.Header Acquisition

namespace VersionLaw
private theorem interpret (q : Query α) (k : α → Query β) (v : View) :
    (q >>= k).run v = (k (q.run v)).run v := by
  induction q with
  | done => rfl
  | bytes _ _ ih => exact ih _

private theorem trace (q : Query α) (k : α → Query β) (b : ByteArray) :
    (q >>= k).spans b = q.spans b ++ (k (q.run b)).spans b := by
  induction q with
  | done => rfl
  | bytes a k ih => exact congrArg (a :: ·) (ih (a.bytes b))

/-- The comparison gives all abstract view results, including the first diagnostic on double failure. -/
theorem answer (x y : Reading α) (v : View) :
    (MonadExcept.orelse' x y).run.run v = match x.run.run v with
      | .ok a => .ok a
      | .error e => match y.run.run v with | .ok a => .ok a | .error _ => .error e := by
  unfold MonadExcept.orelse'
  change ((x.run >>= _) : Query _).run _ = _
  rw [interpret]
  cases hx : x.run.run v with
  | ok a => rfl
  | error e =>
    change ((y.run >>= _) : Query _).run _ = _
    rw [interpret]
    cases y.run.run v <;> rfl

/-- Reading the fallback on a formerly successful file would change this trace even if
    all decoded names agreed. An original refusal includes both traversals. -/
theorem footprint (x y : Reading α) (b : ByteArray) :
    (MonadExcept.orelse' x y).run.spans b = x.run.spans b ++
      (if (x.run.run b).isOk then [] else y.run.spans b) := by
  unfold MonadExcept.orelse'
  change ((x.run >>= _) : Query _).spans _ = _
  rw [trace]
  cases hx : x.run.run b with
  | ok a => simp; rfl
  | error e =>
    change _ ++ ((y.run >>= _) : Query _).spans _ = _
    rw [trace]
    cases y.run.run b <;> change _ ++ (_ ++ []) = _ ++ _ <;> simp [Except.isOk,Except.toBool]
theorem suffix (x y : Reading α) (k : α → Reading β) (b : ByteArray)
    (hx : x.run.run b = .ok a) (hy : y.run.run b = .ok a) (same : x.run.spans b = y.run.spans b) :
    ((x >>= k).run.run b, (x >>= k).run.spans b) = ((y >>= k).run.run b, (y >>= k).run.spans b) := by
  simp only [ExceptT.run_bind,interpret,trace,hx,hy,same]

theorem prefixExists (x : Reading α) (k : α → Reading β) (v : View)
    (h : (x >>= k).run.run v = .ok out) : ∃ a, x.run.run v = .ok a := by
  rw [ExceptT.run_bind,interpret] at h
  cases h0 : x.run.run v with
  | ok a => exact ⟨a,rfl⟩
  | error e => rw [h0] at h; contradiction

end VersionLaw
