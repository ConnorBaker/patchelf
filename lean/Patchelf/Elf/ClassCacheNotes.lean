module
public import Patchelf.Elf.ClassPlacement

@[expose] public section
namespace Patchelf.Elf.ClassView

def nixCacheNoteType : UInt32 := 0x63a86cb6
def nixCacheOwner := "NixOS\x00".toUTF8

structure RuntimeNoteArea where
  segment : Nat
  area : Span
  alignment : Nat
  sharedOrigin : Bool
  deriving Repr, BEq

structure RuntimeCacheNote where
  segment : Nat
  area : Span
  record : Span
  descriptor : Span
  deriving Repr, BEq

/-- A file can be executed by Linux or opened by glibc. Without a supplied
    launch context, the common resource checks both program-table consumers. -/
inductive ProgramTableUse where
  | linuxMain | glibcOpened | both

/-- Choose addresses in each supported mapping world from the file table
    actually used by Linux or glibc to map the original object. A glibc
    heap copy has the original file table as its physical origin. -/
def phtWorlds (v : View) (program : Nat → Slot → Nat) (use : ProgramTableUse) :
    Except String (List (Nat × List LoadPages × List Nat)) := do
  let rows := (List.range v.segments.size).map program
  let loads := rows.filter (fun p => p .kind == 1)
  -- Linux elf_load creates no mapping for a zero-file, zero-memory LOAD.
  -- glibc's object mapper checks congruence even on that record.
  let maps := match use with
    | .linuxMain => loads.filter fun (p : Slot → Nat) => p .fileSize != 0 || p .memorySize != 0
    | _ => loads
  let main := mainPhtAddress v.pht loads
  let mut worlds := []
  for page in [4096,8192,16384,32768,65536] do
    if !(maps.all fun p => p .address%page == p .offset%page) then continue
    let layers := maps.map (loadPages page)
    let dso := glibcPhtAddress v.pht rows layers
    let targets : List (Option Nat) := match use with
      | .linuxMain => [some main]
      | .glibcOpened => [dso]
      | .both => [some main,dso]
    let origins ← phtOrigins v.pht layers targets
    worlds := (page,layers,origins) :: worlds
  need (!worlds.isEmpty) "no supported page size for LOAD offsets"
  return worlds

/-- The shared structural interpretation requires each elected table to have
    the canonical file origin. Observation-only clients can interpret each origin. -/
def checkedPages (v : View) (program : Nat → Slot → Nat) (use : ProgramTableUse := .both) :
    Except String (List (List LoadPages)) := do
  let worlds ← phtWorlds v program use
  worlds.mapM fun (_,layers,origins) => do
    need (origins.all (· == v.pht.pos)) "runtime program table has conflicting page backing"
    return layers

def View.worldValues (v : View) (src : ByteArray) (use : ProgramTableUse)
    (read : Nat → List LoadPages → List Nat → Except String α) : Except String (List (Nat × α)) := do
  let program := fun i => v.format.field src v.format.program (v.phBase i)
  (← phtWorlds v program use).mapM fun (page,layers,origins) => do
    return (page,← read page layers origins)

/-- Read the glibc interpreter address from the PT_INTERP in each elected
    main-program table. A different file origin can carry the same name. -/
def interpreterWorldValues (v : View) (bs : ByteArray)
    (get : List LoadPages → Nat → Except String α) : Except String (List (Nat × α)) := do
  let f := v.format
  v.worldValues bs .linuxMain fun _ layers origins => do
    let [origin] := origins | throw "ambiguous interpreter program table"
    need ((Span.mk origin v.pht.len).within bs.size) "missing mapped interpreter program table"
    let entry := fun i => f.field bs f.program (origin+i*f.program.size)
    let i ← uniqueIndex (Array.range v.segments.size) (fun j => entry j .kind == 3) "mapped interpreter segment"
    get layers (entry i .address)

def checkInterpreterNames (source out path : ByteArray) : Except String Unit := do
  let old ← view source
  let target ← view out
  let wanted := InterpSection.visible path
  let named ← target.section out ".interp"
  let operand := path.push 0
  need (operand.size ≤ named.file.len &&
    out.extract named.file.pos (named.file.pos+operand.size) == operand)
    "named .interp does not contain the requested interpreter operand"
  need ((← target.kernelInterpreter out) == wanted) "PT_INTERP does not designate the requested interpreter path"
  let pages ← phtWorlds old (fun i => old.format.field source old.format.program (old.phBase i)) .linuxMain
  let names ← interpreterWorldValues target out fun layers addr => do
    need (addr+wanted.size+1 ≤ 256^target.format.word) "mapped interpreter address overflow"
    let bytes ← target.runtimeBytes (some layers) out addr (wanted.size+1)
    need (bytes == wanted.push 0) "mapped PT_INTERP does not designate the requested interpreter path"
  need (pages.all fun p => names.any fun q => q.1 == p.1) "interpreter lost a supported LOAD page size"

/-- The proposed loader walks a PT_NOTE's memory extent at its virtual address.
    Keep every compatible page-world origin until the bytes are interpreted. -/
def noteAreasIn (v : View) (size : Nat) (program : Nat → Slot → Nat) (worlds : List (List LoadPages)) :
    Except String (List RuntimeNoteArea) := do
  let mut areas := []
  for i in [:v.segments.size] do
    let p := program i
    if p .kind != 4 || p .memorySize < 12 then continue
    let align := max 4 (p .alignment)
    if align &&& (align-1) != 0 then continue
    let covered := (List.range v.segments.size).any fun j =>
      let load := program j
      load .kind == 1 && load .address ≤ p .address &&
        p .address+p .memorySize ≤ load .address+load .memorySize
    if covered then
      let window := Span.mk (p .address) (p .memorySize)
      let origins ← worlds.mapM fun layers => do
        let some origin := pageOrigin layers window | throw "mapped NOTE lacks a complete file origin"
        return origin
      let distinct := origins.eraseDups
      for origin in distinct do
        let area := Span.mk origin window.len
        need (area.within size) "mapped NOTE file origin outside the file"
        areas := ⟨i,area,align,distinct.length == 1⟩ :: areas
  return areas.reverse

def runtimeNoteAreas (v : View) (size : Nat) (program : Nat → Slot → Nat)
    (use : ProgramTableUse := .both) : Except String (List RuntimeNoteArea) := do
  -- The proposed loader needs a NOTE and a covering LOAD in this same table.
  if v.segments.size < 2 then return []
  noteAreasIn v size program (← checkedPages v program use)

/-- Decode complete NOTE records using segment-relative alignment. The projection
    receives the record, name and descriptor spans relative to the supplied window. -/
def recordsIn (f : Format) (a : RuntimeNoteArea) (bytes : ByteArray)
    (select : Nat → Span → Span → Span → Option α) : Except String (List α) := do
  need (bytes.size == a.area.len && a.alignment ≥ 4) "invalid runtime NOTE window"
  let align := fun n => (n+a.alignment-1)/a.alignment*a.alignment
  let rec walk (pos : Nat) (acc : List α) : Nat → Except String (List α)
    | 0 => pure acc.reverse
    | fuel+1 => do
      if bytes.size < pos+12 then return acc.reverse
      let nameSize := f.read bytes pos 4
      let descSize := f.read bytes (pos+4) 4
      let kind := f.read bytes (pos+8) 4
      let name := pos+12
      let desc := pos+align (12+nameSize)
      let after := desc+descSize
      -- The loader stops this segment before inspecting an out-of-bounds
      -- name or descriptor. Earlier records and the next PT_NOTE still count.
      if name+nameSize > bytes.size || after > bytes.size then return acc.reverse
      let next := min bytes.size (pos+align (after-pos))
      let selected := select kind ⟨pos,next-pos⟩ ⟨name,nameSize⟩ ⟨desc,descSize⟩
      let acc := match selected with | some value => value :: acc | none => acc
      walk next acc fuel
  walk 0 [] (bytes.size/12+1)

def cacheNotesIn (f : Format) (a : RuntimeNoteArea) (bytes : ByteArray) :
    Except String (List RuntimeCacheNote) := do
  let absolute := fun (s : Span) => Span.mk (a.area.pos+s.pos) s.len
  let notes ← recordsIn f a bytes fun kind record name desc =>
    if kind == nixCacheNoteType.toNat && name.bytes bytes == nixCacheOwner then
      some ⟨a.segment,a.area,absolute record,absolute desc⟩
    else none
  need (a.sharedOrigin || notes.isEmpty) "mapped cache location depends on the loader page size"
  return notes

abbrev NoteMeaning := Nat × ByteArray × ByteArray

def RuntimeNoteArea.meanings (a : RuntimeNoteArea) (f : Format) (src : ByteArray) :
    Except String (List NoteMeaning) := do
  let bytes := a.area.bytes src
  recordsIn f a bytes fun kind _ name desc => some (kind,name.bytes bytes,desc.bytes bytes)

/-- Ordered note type, name and descriptor for each program row. Padding and
    placement are erased. All supported page worlds must agree on the result. -/
def View.noteMeanings (v : View) (src : ByteArray) : Except String (Array (List NoteMeaning)) := do
  let program := fun i => v.format.field src v.format.program (v.phBase i)
  let areas ← runtimeNoteAreas v src.size program
  let mut observed : Array (Option (List NoteMeaning)) := Array.replicate v.segments.size none
  for a in areas do
    let notes ← a.meanings v.format src
    if let some previous := observed[a.segment]! then
      need (previous == notes) "retained NOTE meanings depend on the loader page size"
    observed := observed.set! a.segment (some notes)
  return observed.map (·.getD [])

/-- The requested cache may be removed or rebuilt. Other nonempty NOTE groups
    are observed in program-table order, independently of their numeric indices. -/
abbrev RetainedNotes := List (List NoteMeaning)

/-- Ordered nonempty NOTE groups separately for the requested loader roles in
    each supported page-size world. Read the elected PHT itself, even when its
    content differs from the file table which supplies the original LOAD maps. -/
abbrev RoleNotes := List (Nat × List RetainedNotes)

def visitNoteRoles (src : ByteArray) (use : ProgramTableUse)
    (visit : Format → Span → List RuntimeNoteArea → Except String α) :
    Except String (List (Nat × List α)) := do
  let v ← view src
  let f := v.format
  v.worldValues src use fun _ layers origins =>
    origins.mapM fun origin => do
      let table : Span := ⟨origin,v.pht.len⟩
      need (table.within src.size) "elected runtime program table outside file"
      let row := fun i => f.field src f.program (origin+i*f.program.size)
      visit f table (← noteAreasIn v src.size row [layers])

def roleNotes (src : ByteArray) (use : ProgramTableUse := .both) : Except String RoleNotes :=
  visitNoteRoles src use fun f _ areas => do
    return (← areas.mapM (·.meanings f src)).filter (!·.isEmpty)

/-- End of the physical table and NOTE windows actually read by those roles. -/
def noteReadEnd (src : ByteArray) : Except String Nat := do
  let worlds ← visitNoteRoles src .both fun _ table areas => pure <|
    areas.foldl (fun last a => max last (a.area.pos+a.area.len)) (table.pos+table.len)
  return worlds.foldl (fun last (_,ends) => ends.foldl max last) 0

def roleNotesCacheFree (value : RoleNotes) : Bool :=
  value.all fun (_,roles) => roles.all fun groups => groups.all fun rows =>
    rows.all fun (kind,name,_) => !(kind == nixCacheNoteType.toNat && name == nixCacheOwner)

def retainedNotes (src : ByteArray) : Except String RetainedNotes := do
  let v ← view src
  let groups ← v.noteMeanings src
  return groups.toList.filterMap fun rows =>
    let kept := rows.filter fun (kind,name,_) =>
      !(kind == nixCacheNoteType.toNat && name == nixCacheOwner)
    if kept.isEmpty then none else some kept

def checkRetainedNotes (expected : RetainedNotes) (out : ByteArray) : Except String Unit := do
  unless (← retainedNotes out) == expected do
    throw "cache edit changes another mapped NOTE"

inductive NoteFrame where
  | common (value : RetainedNotes)
  | byUse (value : RoleNotes)

def NoteFrame.check (frame : NoteFrame) (out : ByteArray) : Except String Unit := do
  match frame with
  | .common value => checkRetainedNotes value out
  | .byUse value =>
    unless (← roleNotes out) == value do throw "cache edit changes a loader's mapped NOTE meaning"

def RuntimeNoteArea.readAll (f : Format) (src : ByteArray) (areas : List RuntimeNoteArea) :
    Except String (List RuntimeCacheNote) := do
  return (← areas.mapM (fun a => cacheNotesIn f a (a.area.bytes src))).flatten

def View.notesWith (v : View) (src : ByteArray) (program : Nat → Slot → Nat)
    (use : ProgramTableUse := .both) :
    Except String (List RuntimeCacheNote) := do
  let areas ← runtimeNoteAreas v src.size program use
  RuntimeNoteArea.readAll v.format src areas

def View.runtimeCacheNotes (v : View) (src : ByteArray) (use : ProgramTableUse := .both) : Except String (List RuntimeCacheNote) :=
  v.notesWith src (fun i => v.format.field src v.format.program (v.phBase i)) use

end Patchelf.Elf.ClassView
