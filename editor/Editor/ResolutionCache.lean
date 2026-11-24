import Editor.Dynamic
import Editor.ResolutionNote
import Editor.ResolutionSearch

namespace Editor.ResolutionCache

/-- Resolve the names after all preceding path and dependency edits. -/
def build (src : ByteArray) (pageSize : Option Nat) (trace : Option (ByteArray → IO Unit) := none) : IO ByteArray := do
  let names ← IO.ofExcept (Dynamic.namedNames? src)
  let result ← match names with
    | none => pure (.error "no dynamic section (statically linked?)")
    | some ns => ResolutionSearch.descriptor ns trace
  match result with
  | .ok desc => do
    let out ← IO.ofExcept (ResolutionNote.publish src desc pageSize)
    if let some log := trace then
      if out == src then log "resolution cache already up to date".toUTF8
    return out
  | .error reason =>
    if Dynamic.cacheMarker src then
      throw (IO.userError ResolutionNote.stale)
    discard (IO.eprintln s!"warning: --build-resolution-cache: {reason}; no cache written").toBaseIO
    return src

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

end Editor.ResolutionCache
