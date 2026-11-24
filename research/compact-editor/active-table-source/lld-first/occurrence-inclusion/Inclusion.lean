import Former
import Editor.Versions
import Init.Data.Range.Lemmas
open Acquisition Editor.Header Editor.Versions

namespace Occurrence

/-- Up to an old successful leaf, both readers ask for the same bytes in the same order. -/
inductive Extends : Query (Except String α) → Query (Except String α) → Prop
  | refused : Extends (.done (.error e)) q
  | done : Extends (.done (.ok a)) (.done (.ok a))
  | bytes : (∀ b, Extends (p b) (q b)) → Extends (.bytes s p) (.bytes s q)

private theorem same (x : Query (Except String α)) : Extends x x := by
  induction x with
  | done a => cases a <;> constructor
  | bytes s k ih => exact .bytes ih

private abbrev Keeps (p q : Reading α) := Extends p.run q.run

private theorem bind {p q : Reading α} (pq : Keeps p q) {f g : α → Reading β}
    (fg : ∀ a, Keeps (f a) (g a)) : Keeps (p >>= f) (q >>= g) := by
  change Extends (p.run.bind _) (q.run.bind _)
  change Extends p.run q.run at pq
  generalize hp : p.run = x at pq ⊢
  generalize hq : q.run = y at pq ⊢
  clear hp hq
  induction pq with
  | refused => exact .refused
  | done => exact fg _
  | bytes _ ih => exact .bytes ih

private theorem loop (is : List Nat) (f g : Nat → α → Reading (ForInStep α))
    (step : ∀ i a, Keeps (f i a) (g i a)) (a : α) : Keeps (forIn is a f) (forIn is a g) := by
  induction is generalizing a with
  | nil => exact same _
  | cons i is ih =>
    simp only [List.forIn_cons]
    apply bind (step i a)
    intro s
    cases s with
    | done => exact same _
    | yield b => exact ih b

/-- Removing the optional result-count guard preserves all formerly successful acquisition paths. -/
theorem chain_keeps (f : Format) (start stop count width : Nat) (visit : Nat → Nat → Reading (List α)) (cap : Nat) :
    Keeps (chain f start stop count width visit (some cap)) (chain f start stop count width visit none) := by
  unfold chain
  split
  · exact .refused
  apply bind _ (fun _ => same _)
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  apply loop
  intro i state
  split
  · exact .refused
  apply bind (same _)
  intro delta
  repeat' first | exact .refused | exact same _ | (apply bind (same _); intro part) | split

private theorem old_chain : @Former.chain = @chain := rfl

theorem layout_keeps (name : Nat → Reading α) (f : Format) (fileSize pos size count : Nat) (defn : Bool) :
    Keeps (Former.layout name f fileSize pos size count defn) (layout name f fileSize pos size count defn) := by
  unfold Former.layout layout
  simp only [old_chain]
  cases defn
  · exact same _
  by_cases over : pos + size > fileSize <;> simp only [over,ite_true,ite_false]
  · exact .refused
  exact bind (chain_keeps _ _ _ _ _ _ _) (fun _ => same _)

theorem query_keeps (f : Format) (fileSize pos size count : Nat) (defn : Bool) :
    Keeps (Former.wordQuery f fileSize pos size count defn) (wordQuery f fileSize pos size count defn) :=
  bind (layout_keeps _ _ _ _ _ _ _) (fun _ => same _)

/-- The cumulative guard for version needs and their complete read tree are identical. -/
theorem needsUnchanged (f : Format) (fileSize pos size count : Nat) :
    Former.wordQuery f fileSize pos size count false = wordQuery f fileSize pos size count false := rfl

theorem answer {p q : Query (Except String α)} (pq : Extends p q) (v : View)
    (ok : p.run v = .ok a) : q.run v = .ok a := by
  induction pq with
  | refused => contradiction
  | done => exact ok
  | bytes _ ih => exact ih _ ok

theorem footprint {p q : Query (Except String α)} (pq : Extends p q) (b : ByteArray)
    (ok : p.run b = .ok a) : q.spans b = p.spans b := by
  induction pq with
  | refused => contradiction
  | done => rfl
  | bytes _ ih => exact congrArg (_ :: ·) (ih _ ok)

theorem wordsAndTrace (f : Format) (fileSize pos size count : Nat) (d : Bool) (b : ByteArray)
    (ok : (Former.wordQuery f fileSize pos size count d).run.run b = .ok xs) :
    (wordQuery f fileSize pos size count d).run.run b = .ok xs ∧
    (wordQuery f fileSize pos size count d).run.spans b = (Former.wordQuery f fileSize pos size count d).run.spans b :=
  ⟨answer (query_keeps ..) _ ok, footprint (query_keeps ..) _ ok⟩

end Occurrence
#print axioms Occurrence.wordsAndTrace
