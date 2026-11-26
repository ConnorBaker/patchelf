import ResidualPlan

namespace DedicatedReads
open Editor.Header Editor.ResolutionNote Acquisition
open private noteEntries from Editor.ResolutionView

abbrev Claims := List (Area × ByteArray)
abbrev Reads (c : Claims) (q : Reading α) (x : α) :=
  ResidualFile.answer c q.run = some (.ok x)

theorem answer_bind {c : Claims} {q : Query α} {x : α} (k : α → Query β)
    (h : ResidualFile.answer c q = some x) :
    ResidualFile.answer c (q.bind k) = ResidualFile.answer c (k x) := by
  induction q with
  | done y => cases Option.some.inj h; rfl
  | bytes a next ih =>
    cases found : c.find? (fun v => v.1.pos == a.pos && v.1.len == a.len) with
    | none => simp [ResidualFile.answer,found] at h
    | some v =>
      simp only [Query.bind,ResidualFile.answer,found]
      exact ih v.2 (by simpa [ResidualFile.answer,found] using h)

theorem Reads.bind {q : Reading α} {k : α → Reading β} (hq : Reads c q x)
    (hk : Reads c (k x) y) : Reads c (q >>= k) y := by
  exact (answer_bind _ hq).trans hk

theorem Reads.pure (c : Claims) (x : α) : Reads c (pure x) x := rfl

theorem Reads.lift {v : Except String α} (c : Claims) (ok : v = .ok x) :
    Reads c (liftExcept v) x := by subst v; rfl

theorem Reads.fetch {c : Claims} {r : Area} {b : ByteArray}
    (found : c.find? (fun h => h.1.pos == r.pos && h.1.len == r.len) = some (r,b)) :
    Reads c (Acquisition.fetch r) b := by
  simp [Reads,Acquisition.fetch,ResidualFile.answer,found]

theorem entries {c : Claims} {head raw : ByteArray} {size : Nat} {pg : Bool} {t : TableSpec}
    {area : Area} {rows : Array Entry} (spec : tableSpec head pg = .ok t)
    (buf : Reads c (Acquisition.fetch ⟨t.pos,t.stride*t.count⟩) raw)
    (read : table (⟨size,fun i j => raw.extract (i-t.pos) (j-t.pos)⟩ : View) head pg = .ok (area,rows)) :
    Reads c (noteEntries head size pg) rows := by
  unfold noteEntries
  exact (Reads.lift c spec).bind (buf.bind ((Reads.lift c read).bind (Reads.pure c rows)))

theorem mapM {c : Claims} {q : α → Reading β} {v : α → β} (xs : List α)
    (each : ∀ x ∈ xs, Reads c (q x) (v x)) : Reads c (xs.mapM q) (xs.map v) := by
  suffices ∀ acc, Reads c (List.mapM.loop q xs acc) (acc.reverse ++ xs.map v) by
    simpa [List.mapM] using this []
  induction xs with
  | nil => intro acc; simpa [List.mapM.loop] using Reads.pure c acc.reverse
  | cons x xs ih =>
    intro acc
    apply Reads.bind (each x (.head _))
    simpa using ih (fun y m => each y (.tail _ m)) (v x :: acc)

end DedicatedReads
