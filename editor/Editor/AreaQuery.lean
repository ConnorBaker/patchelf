import Editor.Header
open Editor.Header

namespace Acquisition
inductive Query (α : Type) where
  | done (value : α)
  | bytes (area : Area) (next : ByteArray → Query α)

def Query.run (file : View) : Query α → α
  | .done x => x
  | .bytes a k => (k (file.area a)).run file

def Query.spans (file : View) : Query α → List Area
  | .done _ => []
  | .bytes a k => a :: (k (file.area a)).spans file

theorem Query.locality (q : Query α) (before after : ByteArray)
    (agree : ∀ a ∈ q.spans before, a.bytes after = a.bytes before) :
    q.run after = q.run before := by
  induction q with
  | done => rfl
  | bytes a k ih =>
    simp only [run,View.area_source,agree a (by simp [spans])]
    exact ih _ (fun r h => agree r (List.mem_cons_of_mem a h))

def Query.bind (q : Query α) (k : α → Query β) : Query β :=
  match q with
  | .done a => k a
  | .bytes a rest => .bytes a (fun bs => (rest bs).bind k)

instance : Monad Query where
  pure := Query.done
  bind := Query.bind

theorem Query.run_bind (q : Query α) (k : α → Query β) (v : View) :
    (q.bind k).run v = (k (q.run v)).run v := by
  induction q with
  | done => rfl
  | bytes a next ih => exact ih _

abbrev Reading := ExceptT String Query

def fetch (a : Area) : Reading ByteArray := ExceptT.mk (.bytes a (fun b => .done (.ok b)))

def field (f : Format) (offset width : Nat) : Reading Nat := do
  let bytes ← fetch ⟨offset,width⟩
  liftExcept (f.read bytes 0 width)

end Acquisition
