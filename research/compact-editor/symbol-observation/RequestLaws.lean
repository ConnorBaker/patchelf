import Editor.SymbolRename
import Editor.SymbolVersion
import Mathlib.Logic.Function.Conjugate

namespace SymbolRequest
open Editor

/-- All symbol names and their ordinal order survive a version request. -/
theorem clear_names (wanted : List ByteArray) :
    Function.Semiconj (fun rs : SymbolVersion.Reading => rs.map Prod.fst)
      (SymbolVersion.cleared · wanted) id := by
  intro rs
  simp [SymbolVersion.cleared,Array.map_map, Function.comp_def]

theorem rename_names (names : SymbolRename.NameMap) :
    Function.Semiconj SymbolRename.Reading.names (SymbolRename.renamed · names)
      (Array.map (fun n => names.getD n n)) := fun _ => rfl

theorem rename_pair (first second : SymbolRename.NameMap) :
    Function.Semiconj SymbolRename.Reading.names
      ((SymbolRename.renamed · second) ∘ (SymbolRename.renamed · first))
      (Array.map (fun n => second.getD n n) ∘ Array.map (fun n => first.getD n n)) :=
  (rename_names second).comp_right (rename_names first)
end SymbolRequest

namespace SymbolRequest
open Editor

/-- Every selected original ordinal already offers the unversioned symbol.
    The real ELF action returns the source even when the runtime writer's
    stronger ownership requirements would be unavailable. -/
theorem clear_already {src ver rs} {names : List ByteArray}
    (original : SymbolVersion.named src = .ok (ver,rs))
    (ones : ∀ r ∈ rs, r.1 ∈ names → r.2 = 1) :
    SymbolVersion.clear src names = .ok src := by
  apply SymbolVersion.clear_unchanged original
  apply Array.ext
  · simp [SymbolVersion.cleared]
  · intro i h₁ h₂
    simp only [SymbolVersion.cleared,Array.getElem_map]
    by_cases h : rs[i].1 ∈ names
    · simp [h]; exact Prod.ext rfl (ones _ (Array.getElem_mem h₂) h).symm
    · simp [h]
end SymbolRequest
