import ElfTheory.FirstPathPublication

open Editor Editor.Header ElfTheory Addition

namespace CachedAddAgreement

/-- Path publisher from 864961899, evaluated with the common path chooser. -/
def earlier (src name : ByteArray) (force : Bool) : Option ByteArray := do
  let o ← Removal.original? src
  let (erase,_) ← (ResolutionNote.erasure (fun _ _ _ => .ok []) src).toOption
  let mid := emit src erase
  let target ← OccurrenceErase.remaining src
  guard (ResolutionNote.state (View.schedule src erase) = target)
  let f ← Removal.original? mid
  guard (o.rows == f.rows && o.tables == f.tables && o.lines == f.lines &&
    o.root.named.file == f.root.named.file && o.root.runtime.va == f.root.runtime.va &&
    LoadMapping.agrees o.root.programs f.root.programs)
  let edit ← pathSchedule? mid name force (direct? mid name force)
  let ws := erase ++ edit.val
  let spans ← Removal.subscribers? src o.root o.rows (targets ws)
  guard (spans.all (·.stop ≤ src.size) && preserves src spans ws)
  return emit src ws


theorem same_path : earlier src name force = invalidated? src name force := by
  simp only [earlier,invalidated?,invalidateWith?,Option.bind_eq_bind,Option.bind_map,Function.comp_def]

theorem absent (read : ResolutionNote.inspect src = .ok ⟨none,[]⟩) :
    addWithCache? src ns = add? src ns := by simp [addWithCache?,read,Except.toOption]

theorem malformed (read : ResolutionNote.inspect src = .error e) :
    addWithCache? src ns = add? src ns := by simp [addWithCache?,read,Except.toOption]

theorem empty : addWithCache? src [] = add? src [] := by simp [addWithCache?]

end CachedAddAgreement
