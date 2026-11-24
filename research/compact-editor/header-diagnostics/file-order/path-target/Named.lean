import Editor.Dynamic
import Batteries.Tactic.OpenPrivate
open Editor
open private withPath withNamedInput from Editor.Dynamic

/-- The traced original read succeeds on every source already admitted for editing. -/
theorem pathNames_printed (src : ByteArray) (allow first append : Bool) (names : Dynamic.Names)
    (h : Dynamic.pathNames? src allow first append = .ok (some names)) :
    ∃ path, Dynamic.printPath? src = .ok (some path) := by
  unfold Dynamic.pathNames? Dynamic.printPath? withPath withNamedInput at *
  simp only [bind, Except.bind, pure, Except.pure] at *
  repeat' first | split at h <;> simp_all | contradiction

#print axioms pathNames_printed
