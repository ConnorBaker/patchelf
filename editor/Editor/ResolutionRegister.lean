import Editor.ResolutionView
import Editor.ResolutionSearch

namespace Editor.ResolutionNote
open Header (Area Entry Writes emit)

/-- Register the packet in the active PT_NOTE and append one section without
    renumbering existing sections. An allocated name table can reuse a spelling. -/
def registration (src : ByteArray) (endOfFile : Nat) (st : Area) (sectionCount : Nat)
    (names program : Entry) (stored : Option Nat) (pos va prefixSize recordSize : Nat) : E Writes := do
  let f := Header.format src
  let existing := names.file.bytes src
  let reuse := stored.isSome
  let zeros n : ByteArray := ⟨Array.replicate n 0⟩
  let field := f.putWord program.base
  let pg := [field (f.rowOffset true) pos,field (f.rowAddress true) va,field f.physical va,
    field (f.rowSize true) (prefixSize+recordSize),field f.memorySize (prefixSize+recordSize),field (f.rowAlignment true) 4]
  let nameBytes := if reuse then ByteArray.empty else existing ++ sectionName.push 0
  let tablePos := aligned (endOfFile+nameBytes.size) f.width
  let namesBase := names.base-st.pos
  let table := if reuse then st.bytes src else emit (st.bytes src) [f.putWord namesBase (f.rowOffset false) endOfFile,
    f.putWord namesBase (f.rowSize false) nameBytes.size]
  let row := emit (zeros (f.stride false)) [(0,f.encode (stored.getD existing.size) 4),(4,f.encode 7 4),
    f.putWord 0 8 2,f.putWord 0 (f.rowOffset false) (pos+prefixSize),
    f.putWord 0 (f.rowAddress false) (va+prefixSize),f.putWord 0 (f.rowSize false) recordSize,
    f.putWord 0 (f.rowAlignment false) 4]
  unless tablePos+table.size+row.size < f.limit do throw "cache directories exceed address width"
  return pg ++ [f.putWord 0 (f.pick 32 40) tablePos,(f.pick 48 60,f.encode (sectionCount+1) 2),
    (endOfFile,nameBytes ++ zeros (tablePos-endOfFile-nameBytes.size) ++ table ++ row)]

def stale := "--build-resolution-cache: a resolution cache note is already present; rebuild from an unpatched binary"

end Editor.ResolutionNote

namespace Editor.ResolutionSearch

/-- Interpret BUILD against the installation after all preceding edits.
    Each admitted file representation supplies its original reader and publisher. -/
def buildWith (src : ByteArray) (readNames : Except String (Option (List (Nat × ByteArray))))
    (marked : Unit → Bool) (publish : ByteArray → Except String ByteArray)
    (trace : Option (ByteArray → IO Unit) := none) : IO ByteArray := do
  let names ← IO.ofExcept readNames
  let result ← match names with
    | none => pure (.error "no dynamic section (statically linked?)")
    | some ns => ResolutionSearch.descriptor ns trace
  match result with
  | .ok desc => do
    let out ← IO.ofExcept (publish desc)
    if let some log := trace then
      if out == src then log "resolution cache already up to date".toUTF8
    return out
  | .error reason =>
    if marked () then
      throw (IO.userError ResolutionNote.stale)
    discard (IO.eprintln s!"warning: --build-resolution-cache: {reason}; no cache written").toBaseIO
    return src

end Editor.ResolutionSearch
