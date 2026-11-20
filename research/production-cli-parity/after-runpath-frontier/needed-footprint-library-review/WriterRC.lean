import Mathlib.Control.Monad.Writer
universe u
variable {File Slice α β : Type u}
abbrev Query (File Slice : Type u) := WriterT (List Slice) (ReaderT File (Except String))
example (q : Query File Slice α) (k : α → Query File Slice β) (file : File) :
    ((q >>= k).run file) = (do
      let (a,ss) ← q.run file
      let (b,ts) ← (k a).run file
      return (b,ss++ts) : Except String (β × List Slice)) := by
  change q.run file >>= _ = _
  cases h : q.run file with
  | error => rfl
  | ok p =>
    obtain ⟨a,ss⟩ := p
    change (fun (b,ts) => (b, ss ++ ts)) <$> (k a).run file = _
    change (fun (b,ts) => (b, ss ++ ts)) <$> (k a).run file =
      (do let (b,ts) ← (k a).run file; return (b,ss++ts))
    cases (k a).run file <;> rfl
