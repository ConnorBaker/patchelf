import ElfTheory.Addition

open ElfTheory Editor Editor.Header
namespace UnmarkedNotes

private theorem startup (free : ResolutionNote.inspect src = .ok ⟨none,[]⟩) :
    Removal.licensesStartup? src g old new seen true op =
      Removal.licensesStartup? src g old new seen false op := by
  simp only [Removal.licensesStartup?,free,Except.toOption]
  rfl

/-- Original path enrollment in the editor at 248092be5. -/
private def prior (o : Removal.Original src) (after : List Removal.Row) (ws : Writes) (dynamic : Bool) := do
  guard (ResolutionNote.state (View.schedule src ws) = (some (ResolutionNote.Views.mk none []),(ResolutionNote.state src).2))
  let targets := (ws.map fun (w : Nat × ByteArray) => Area.mk w.1 w.2.size) ++ (if dynamic then [o.root.named.file] else [])
  let seen ← Removal.subscribers? src o.root o.rows targets
  let _ ← Removal.licensesStartup? src o.root o.rows after seen true
  return seen

/-- On an unmarked source, every proposed schedule gets the same optional, ordered roster. -/
theorem same_enrollment (free : ResolutionNote.inspect src = .ok ⟨none,[]⟩) (o : Removal.Original src) :
    prior o after ws dynamic = Addition.enrolled? o after ws dynamic true := by
  have original : ResolutionNote.state src = (some ⟨none,[]⟩,(ResolutionNote.state src).2) :=
    Prod.ext (by simp [free,Except.toOption]) rfl
  simp only [prior,Addition.enrolled?,←original,startup free,Bool.not_true,Bool.and_false,ite_true]

end UnmarkedNotes
