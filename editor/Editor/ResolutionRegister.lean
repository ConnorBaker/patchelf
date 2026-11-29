import Editor.ResolutionErase
import Editor.ResolutionSearch
import Editor.Window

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

def requested (original : NoteState) (desc packet : ByteArray) (new : Option (List Bool)) (i : Nat) : Option NoteState :=
  (do
    let ⟨some ⟨none,[]⟩,some (ss,ps)⟩ := original | none
    let next : List (ByteArray × List (Option ByteArray)) ← match ps[i]? with
      | some (b,ws) => pure (ps.set i (b++packet,ws.map (Option.map (·++packet))))
      | none => do
        guard (i == ps.length)
        pure (ps ++ [(packet,(← new).map fun yes : Bool => if yes then some packet else none)])
    return (ss++[packet],next)).map fun c => (some ⟨some (some desc),[desc]⟩,some c)

abbrev Occurrence (src desc : ByteArray) (new : Option (List Bool)) (out : ByteArray) :=
  ∃ i, some (state out) = requested (state src) desc (encode (Header.format src) desc) new i

abbrev Built (src desc : ByteArray) (new : Option (List Bool)) := {out // Occurrence src desc new out}

theorem Built.reads (r : Built src desc new) : inspect r.val = .ok ⟨some (some desc),[desc]⟩ := by
  obtain ⟨i,h⟩ := r.property
  obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp h.symm
  have reading := congrArg Prod.fst eq
  have e : (inspect r.val).toOption = some ⟨some (some desc),[desc]⟩ := by simpa using reading.symm
  revert e
  generalize inspect r.val = x
  cases x <;> simp [Except.toOption]

structure Packet (src desc : ByteArray) where
  programs : Section.Table
  sections : Section.Table
  labels : Entry
  stored : Option Nat

def Packet.acquire (src desc : ByteArray) : E (Packet src desc) := do
  unless validDescriptor desc do throw "invalid resolution cache descriptor terminators"
  let (ps,ss) ← Header.readDirectory src
  let names ← Section.stringTable src ss.2
  let f := Header.format src
  let stored := if names.va == 0 then none else StringPool.stored (names.file.bytes src) sectionName
  unless (← f.read src (names.base+8) f.width) &&& 2 == 0 && ss.2.size+1 < 0xff00 &&
      (names.va == 0 || stored.isSome) && desc.size < 2^32 do throw "unsupported cache section directory"
  return ⟨ps,ss,names,stored⟩

def Packet.notes (p : Packet src desc) := p.programs.2.toList.filter (·.kind == 4)
def Packet.metadata (p : Packet src desc) := [Area.mk 0 (Header.format src).headerSize,p.programs.1,p.sections.1]
def Packet.spans (p : Packet src desc) := (p.sections.2.toList.filter (·.kind != 8)).map (·.file) ++
  (p.programs.2.toList.filter (fun x => x.kind != 1 && x.kind != 6)).map (·.file)
def Packet.prior (p : Packet src desc) (i : Nat) := ((p.notes[i]?).map (·.file.bytes src)).getD .empty
def Packet.body (p : Packet src desc) (i : Nat) := p.prior i ++ encode (Header.format src) desc

def Packet.extendible (p : Packet src desc) (n : Entry) := n.alignment ≤ 4 && covered p.programs.2 n &&
  n.extent == n.file.len && (scan (Header.format src) (n.file.bytes src) 4).2 == n.file.len &&
  (mappedNotes src p.programs.2 n).toOption.any (List.all · (· == n.file.bytes src))

/-- An attached packet leaves the program directory at its original address.
    Take the next original NOTE and LOAD if their permissions or later readings decline it. -/
def Packet.attached (p : Packet src desc) (alignment : Nat → Bool) (use : Nat → Header.Tail → E (Option α)) :=
  p.notes.zipIdx.findSomeM? fun (n,i) => do
    unless alignment n.alignment && p.extendible n do return none
    p.programs.2.toList.findSomeM? fun l => do
      let some t := Header.readableTail? src p.programs.2 p.sections.2 p.metadata n l (p.body i).size false | return none
      unless t.pos%4 == 0 && t.va%4 == 0 do return none
      use i t

/-- Registration and publication from physical placement writes. A prospective file can
    offer a different backing for an existing reader if it still contains the required bytes. -/
def Packet.place (p : Packet src desc) (new : Option (List Bool)) (i pos va : Nat) (ws : Writes)
    (allowed : Header.View → Array Entry → Writes → Header.View → Bool) : E (Option (Built src desc new)) := do
  let stage := Header.View.schedule src ws
  let (_,ps) ← Section.rows stage true
  let some ph := (ps.toList.filter (·.kind == 4))[i]? | throw "lost original PT_NOTE"
  let packet := encode (Header.format src) desc
  let rs ← registration src stage.size p.sections.1 p.sections.2.size p.labels ph p.stored pos va (p.prior i).size packet.size
  let result := Header.View.schedule src (ws++rs)
  unless allowed stage ps rs result do return none
  let some ⟨expected,hs⟩ := (requested (state src) desc packet new i).attach | return none
  if h : state result = expected then
    return some ⟨emit src (ws++rs),i,by simpa only [result,Header.View.schedule_eq] using (congrArg some h).trans hs.symm⟩
  return none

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
