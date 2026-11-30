import Editor.Dynamic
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

def removePaths (src : ByteArray) :=
  if Dynamic.cacheMarker src && (Dynamic.pathsAbsent src).toOption == some true then ResolutionNote.pathDrop src
  else edit src (fun _ => pure true) (Dynamic.remove · true [])

end Editor.ResolutionCache
