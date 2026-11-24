import Editor.ResolutionSearch

namespace Editor.ResolutionSearch

/-- The primitive produces the specified observation and preserves the filesystem assumptions. -/
def Observes (P : Void IO.RealWorld → Prop) (action : IO α) (value : α) : Prop :=
  ∀ w, P w → ∃ w', action w = .ok value w' ∧ P w'

theorem Observes.pure : Observes P (pure a) a := fun w hw => ⟨w, rfl, hw⟩

theorem Observes.bind {x : IO α} {a : α} {f : α → IO β} {b : β} (hx : Observes P x a)
    (hf : Observes P (f a) b) : Observes P (x >>= f) b := by
  intro w hw
  obtain ⟨w', h, h'⟩ := hx w hw
  change ∃ t, EST.bind x f w = .ok b t ∧ P t
  simp only [EST.bind, h]
  exact hf w' h'

private theorem seqId {x : IO α} {a : Id α} {f : α → IO β} {g : α → Id β}
    (hx : Observes P x a) (hf : Observes P (f a) (g a)) :
    Observes P (x >>= f) (a >>= g) := hx.bind hf

private theorem each {xs : List α} {f : α → β → IO (ForInStep β)} {g : α → β → Id (ForInStep β)}
    (h : ∀ i ∈ xs, ∀ b, Observes P (f i b) (g i b)) (b : β) :
    Observes P (forIn xs b f) (forIn (m := Id) xs b g) := by
  induction xs generalizing b with
  | nil => exact .pure
  | cons i xs ih =>
    rw [List.forIn_cons, List.forIn_cons]
    apply Observes.bind (h i (by simp) b)
    cases hh : g i b with
    | done z => simpa [bind, hh] using (Observes.pure (P := P) (a := z))
    | yield z => simpa [bind, hh] using ih (fun a ha => h a (by simp [ha])) z

abbrev directories (names : List (Nat × ByteArray)) :=
  SearchPath.components (((names.findRev? (·.1 == 29)).orElse
    (fun _ => names.findRev? (·.1 == 15))).map Prod.snd |>.getD .empty) true

/-- Only probes of original search components and slash-free NEEDED names constrain the snapshot. -/
structure Snapshot (P : Void IO.RealWorld → Prop) (names : List (Nat × ByteArray))
    (hint readable : ByteArray → Bool) : Prop where
  directory : ∀ d ∈ directories names, Observes P (searchHint d) (hint d)
  library : ∀ d ∈ directories names, hint d = false → ∀ l, (1,l) ∈ names →
    l.data.contains 47 = false → Observes P (readableFile (d.push 47 ++ l)) (readable (d.push 47 ++ l))

theorem Snapshot.observed (snap : Snapshot P names hint readable) :
    Observes P (descriptor names) (resolve (m:=Id) hint readable names) := by
  unfold descriptor resolve
  dsimp only
  split
  · exact .pure
  · simp only [pure_bind]
    refine seqId (each ?_ _) ?_
    · intro d hm b
      apply seqId (snap.directory d hm)
      refine seqId (each ?_ _) ?_
      · intro l hl c
        split
        · exact .pure
        · have hl' := List.mem_filter.mp hl
          obtain ⟨⟨t,n⟩, hn, eq⟩ := List.mem_filterMap.mp hl'.1
          dsimp at eq
          split at eq <;> simp_all only [Option.some.injEq, reduceCtorEq, Bool.not_eq_true', beq_iff_eq]
          have h := snap.library d hm (by simp_all) l hn (by simpa using hl'.2)
          apply seqId h
          split <;> exact .pure
      · exact .pure
    · split <;> exact .pure

/-- Relative components and names containing '$' defer before any filesystem probe. -/
theorem Snapshot.deferred (h : ∀ d ∈ directories names, d[0]? != some 47 || d.data.contains 36) :
    Snapshot P names (fun _ => true) (fun _ => false) where
  directory d hd := by simp only [searchHint, h d hd, if_true]; exact .pure
  library _ _ hf := by contradiction

end Editor.ResolutionSearch
