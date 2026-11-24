import Editor.Header
open Editor.Header

namespace Acquisition
inductive Query (α : Type) where
  | done (value : α)
  | bytes (area : Area) (next : ByteArray → Query α)

def Query.run (file : ByteArray) : Query α → α
  | .done x => x
  | .bytes a k => (k (a.bytes file)).run file

def Query.spans (file : ByteArray) : Query α → List Area
  | .done _ => []
  | .bytes a k => a :: (k (a.bytes file)).spans file

theorem Query.locality (q : Query α) (before after : ByteArray)
    (agree : ∀ a ∈ q.spans before, a.bytes after = a.bytes before) :
    q.run after = q.run before := by
  induction q with
  | done => rfl
  | bytes a k ih =>
    simp only [run,agree a (by simp [spans])]
    exact ih _ (fun r h => agree r (List.mem_cons_of_mem a h))

end Acquisition
