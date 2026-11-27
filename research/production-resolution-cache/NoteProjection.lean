import Editor.ResolutionErase

namespace NoteProjection
open Editor.Header Editor.ResolutionNote

export Editor.ResolutionNote (scanWith)

/-- Includes every malformed-input return, first-record stop and final cursor. -/
theorem scan_eq (f : Format) (bytes : ByteArray) (a : Nat) (named : Bool) :
    scan f bytes a named = scanWith f bytes a (fun _ desc => desc.bytes bytes) named := rfl


private def projectStep (g : α → β) : ForInStep α → ForInStep β
  | .done x => .done (g x)
  | .yield x => .yield (g x)

private theorem projectLoop (xs : List ι) (f : ι → α → Id (ForInStep α)) (k : ι → β → Id (ForInStep β))
    (g : α → β) (s : α) (step : ∀ i v, k i (g v) = projectStep g (f i v)) :
    forIn xs (g s) k = g (forIn (m := Id) xs s f) := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
    rw [List.forIn_cons,List.forIn_cons,step]
    cases f i s with
    | done x => rfl
    | yield x => exact ih x

private theorem finished (g : α → β) (s : Nat × List α) (t : Nat × List β)
    (h : t = (s.1,s.2.map g)) : (s.2.reverse.map g,s.1) = (t.2.reverse,t.1) := by
  simp [h]

theorem scan_map (f : Format) (b : ByteArray) (a : Nat) (project : Area → Area → α) (g : α → β) (named : Bool) :
    Prod.map (List.map g) id (scanWith f b a project named) =
      scanWith f b a (fun frame desc => g (project frame desc)) named := by
  simp only [scanWith,Std.Legacy.Range.forIn_eq_forIn_range']
  split
  · rfl
  · apply finished
    apply projectLoop (s := (0,[])) (g := fun s : Nat × List α => (s.1,s.2.map g))
    intro i s
    dsimp
    repeat' split <;> try rfl
/-- The physical tail can end after a descriptor and before its padding. -/
example (f : Format) :
    let b := (encode f ⟨#[65,66]⟩).extract 0 22
    scanWith f b 4 (fun frame desc => (frame.stop,desc.stop)) = ([(24,22)],24) := by
  obtain ⟨w,be⟩ := f
  cases w <;> cases be <;> decide +kernel

end NoteProjection
