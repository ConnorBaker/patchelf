import Patchelf.Elf.MappedPathSet
namespace Patchelf.Elf.ClassView.MappedPathSet
def originalChoice (src : ByteArray) (source : Option PathNameSource) (text : ByteArray)
    (force : Bool) (ordinary : Except String ByteArray) : Except String ByteArray := do
  let some source := source | ordinary
  if let .ok same := check src source text force src then return same
  match ordinary >>= finish src source text force with
  | .ok out => return out
  | .error _ =>
    match stored src source (if force then 15 else 29) text >>= finish src source text force with
    | .ok out => return out
    | .error _ => shortened src source text force >>= finish src source text force


private def visit (clean : ByteArray → ByteArray) (test : ByteArray → Except String ByteArray)
    (c : Except String ByteArray) (prior : List ByteArray) (more : String → List ByteArray → Except String ByteArray) :=
  match c with
  | .error msg => more msg prior
  | .ok b => (test (clean b)).tryCatch fun msg => more msg (clean b :: prior)
private def ordered (a b : Except String ByteArray) (last : Unit → Except String ByteArray) :=
  a.orElseLazy fun _ => b.orElseLazy last
private def priority (clean test) (a b st sh : Except String ByteArray) (end_ : String → List ByteArray → Except String ByteArray) :=
  ordered a b fun _ => visit clean test st [] fun _ xs => visit clean test sh xs end_
private def old (clean : ByteArray → ByteArray) (test : ByteArray → Except String ByteArray) (a b st sh : Except String ByteArray) :=
  ordered a b fun _ => (st >>= (test ∘ clean)).orElseLazy fun _ => sh >>= (test ∘ clean)
private theorem ordered_cases (clean test a b st sh end_) :
    match old clean test a b st sh with
    | .ok out => priority clean test a b st sh end_ = .ok out
    | .error err => ∃ xs, priority clean test a b st sh end_ = end_ err xs := by
  cases a with
  | ok => rfl
  | error =>
    cases b with
    | ok => rfl
    | error =>
      cases st with
      | error =>
        cases sh with
        | error => exact ⟨[], rfl⟩
        | ok y =>
          cases h : test (clean y) <;> simp [old,priority,ordered,Except.orElseLazy,visit,Bind.bind,Except.bind,Except.tryCatch,h] <;> exact ⟨_,rfl⟩
      | ok x =>
        cases hx : test (clean x) with
        | ok => simp [old,priority,ordered,Except.orElseLazy,visit,Bind.bind,Except.bind,Except.tryCatch,hx]
        | error =>
          cases sh with
          | error => simp [old,priority,ordered,Except.orElseLazy,visit,Bind.bind,Except.bind,Except.tryCatch,hx]; exact ⟨_,rfl⟩
          | ok y =>
            cases hy : test (clean y) <;> simp [old,priority,ordered,Except.orElseLazy,visit,Bind.bind,Except.bind,Except.tryCatch,hx,hy] <;> exact ⟨_,rfl⟩


private theorem old_equation (src s t f w) :
    originalChoice src (some s) t f w = old (cleaned src s) (check src s t f)
      (check src s t f src) (w >>= finish src s t f)
      (stored src s (if f then 15 else 29) t) (shortened src s t f) := by
  unfold originalChoice old ordered
  simp only [pure_bind]
  unfold Except.orElseLazy
  cases check src s t f src <;> try rfl
  cases w >>= finish src s t f <;> try rfl
  change (match stored src s (if f then 15 else 29) t >>= finish src s t f with
    | .ok out => pure out | .error _ => shortened src s t f >>= finish src s t f) = _
  cases hs : stored src s (if f then 15 else 29) t
  · rfl
  · rename_i b
    change (match finish src s t f b with | .ok out => pure out | .error _ => _) = _
    unfold finish
    dsimp only [Bind.bind,Except.bind,Function.comp_apply]
    cases check src s t f (cleaned src s b) <;> rfl
private theorem new_equation (src s t f w ex) :
    chooseSet src (some s) t f w ex = priority (cleaned src s) (check src s t f)
      (check src s t f src) (w >>= finish src s t f)
      (stored src s (if f then 15 else 29) t) (shortened src s t f) ex := by
  unfold chooseSet priority ordered visit
  simp only [pure_bind]
  unfold Except.orElseLazy
  cases check src s t f src <;> try rfl
  cases w >>= finish src s t f <;> rfl
theorem same_or_exhausted (src s t f w) (exhausted : String → List ByteArray → Except String ByteArray) :
    match originalChoice src (some s) t f w with
    | .ok out => chooseSet src (some s) t f w exhausted = .ok out
    | .error e => ∃ missed, chooseSet src (some s) t f w exhausted = exhausted e missed := by
  simp only [old_equation,new_equation]
  exact ordered_cases ..
end Patchelf.Elf.ClassView.MappedPathSet
