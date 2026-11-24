import FirstPath

open Editor
open private Image image Image.names withPath withNamedInput require from Editor.Dynamic

/-- Each successful checked path read exposes the original public spelling for its elected path. -/
theorem originalAppendSpelling (checked : Dynamic.pathNames? src true false true = .ok (some ns))
    (role : (ns.lookup 29 <|> ns.lookup 15) = some p) : Dynamic.printPath? src = .ok (some p) := by
  unfold Dynamic.pathNames? Dynamic.printPath? withPath withNamedInput at *
  simp only [bind, Except.bind, pure, Except.pure] at *
  repeat' first | split at checked <;> simp_all | contradiction
  cases h : image src <;> simp_all [require, pure, Except.pure, throw]
  repeat' split at * <;> simp_all [Option.all_eq_true]
  symm
  solve_by_elim
