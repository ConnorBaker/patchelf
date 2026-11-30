import Editor.Dynamic
import ElfTheory.CachedReplacement
import Editor.ResolutionNote
import Editor.ResolutionSearch

namespace Editor.ResolutionCache

/-- Resolve the names after all preceding path and dependency edits. -/
def build (src : ByteArray) (pageSize : Option Nat) (trace : Option (ByteArray → IO Unit) := none) : IO ByteArray :=
  ResolutionSearch.buildWith src (Dynamic.namedNames? src) (fun _ => Dynamic.cacheMarker src)
    (ResolutionNote.publish src · pageSize) trace

/-- Re-elect cache records on the file returned by the edit. -/
def edit (src : ByteArray) (invalidates : Unit → Except String Bool)
    (applyEdit : ByteArray → Except String ByteArray) : Except String ByteArray := do
  unless Dynamic.cacheMarker src do return ← applyEdit src
  let drop ← invalidates ()
  let before ← ResolutionNote.inspect src
  let input ← if drop then ResolutionNote.drop src else pure src
  let out ← applyEdit input
  let expected := if drop then ⟨none,[]⟩ else before
  unless (← ResolutionNote.inspect out) == expected do throw "edited ELF has inconsistent resolution note"
  return out

def remove (src : ByteArray) (rule : ElfTheory.Removal.Filter) : Except String ByteArray :=
  (ElfTheory.CachedReplacement.remove? src rule).elim (.error "cannot preserve original removal readings") .ok

abbrev removePaths (src : ByteArray) := remove src .paths

end Editor.ResolutionCache
