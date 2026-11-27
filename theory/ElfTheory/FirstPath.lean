import ElfTheory.Addition
import ElfTheory.FirstPathSource
import ElfTheory.ExistingBytes
import ElfTheory.ExtendedLoad
import ElfTheory.FirstPathO32
import Editor.SectionSymbols

namespace ElfTheory.FirstPath
open Editor Editor.Header

deriving instance DecidableEq for Area, Entry

/-- The last retained section by original file offset, with directory order
    breaking ties exactly as in a stable sort. -/
def terminal (ss : Array Entry) (pool : Entry) : Option Entry :=
  ((ss.toList.drop 1).filter (·.base != pool.base)).reverse.maxOn? (·.file.pos)

def decoded (indices : List Nat) (bytes : ByteArray) := indices.mapM (StringPool.lookup bytes)

/-- Decode each section name at its original directory ordinal. -/
def labelDirectory (size : Nat) : Acquisition.Reading (List ByteArray) := do
  let (_,ss,a) ← ResolutionNote.sectionDirectory size
  let bytes ← Acquisition.fetch a
  liftExcept (decoded (ss.toList.map (·.nameIndex)) bytes)

/-- A backing is either already read at this position, or supplied by one
    extension with its original page-owner proof. -/
inductive Location (src : ByteArray) (ps : Array Entry) (idx pos len : Nat) where
  | existing (load : Entry) (selected : ps[idx]? = some load)
      (inside : load.file.covers ⟨pos,len⟩)
      (mapped : ((NeededRead.mapped ps (load.va+(pos-load.file.pos)) len).run.run src).toOption = some ⟨pos,len⟩)
  | extended (offer : ExtendedLoad.Offer src ps idx pos len)

namespace Location
variable (l : Location src ps idx pos len)
def grows := match l with | .existing .. => false | .extended _ => true
def va := match l with | .existing r .. => r.va+(pos-r.file.pos) | .extended e => e.va
def programs := match l with | .existing .. => ps | .extended e => e.programs
def writes : Writes := match l with | .existing .. => [] | .extended e => e.writes
theorem retains_owner {p : Entry} (read : pageOwner ps q lo = some p) :
    ∃ r, pageOwner l.programs q lo = some r ∧ r.info = p.info ∧
      ∀ hi, fileOrigin r q lo hi = fileOrigin p q lo hi := by
  cases l with
  | existing => exact ⟨p,read,rfl,fun _ => rfl⟩
  | extended e => exact e.retains_owner read
end Location

/-- A new spelling and one new occurrence in the original DYNAMIC table. The chosen
    LOAD supplies the virtual address of the retained pool and its appended name. -/
structure Plan (src name : ByteArray) where
  original : Removal.Original src true
  pool : Entry
  labels : Entry
  labelRoot : (Section.stringTable src original.root.sections).toOption = some labels
  names : List ByteArray
  nameRoot : ((labelDirectory src.size).run.run src).toOption = some names
  tail : Entry
  tailRoot : terminal original.root.sections pool = some tail
  ordinal : Nat
  pos : Nat
  loc : Location src original.root.programs ordinal pos (pool.file.len+name.size+1)
  term : Nat
  metadata : Writes
  held : List Area

theorem Plan.last_offset (p : Plan src name) (row : Entry)
    (inside : row ∈ p.original.root.sections.toList.drop 1) (kept : row.base ≠ p.pool.base) :
    row.file.pos ≤ p.tail.file.pos := by
  let xs := ((p.original.root.sections.toList.drop 1).filter (·.base != p.pool.base)).reverse
  have mem : row ∈ xs := List.mem_reverse.mpr (List.mem_filter.mpr ⟨inside,by simpa using kept⟩)
  have elected : xs.maxOn? (·.file.pos) = some p.tail := p.tailRoot
  have h := List.le_apply_get_maxOn?_of_mem (f := fun r : Entry => r.file.pos) mem
  simpa only [elected,Option.get_some] using h

abbrev Plan.va (p : Plan src name) := p.loc.va
abbrev Plan.programs (p : Plan src name) := p.loc.programs

def Plan.payload (p : Plan src name) := p.pool.file.bytes src ++ name.push 0

def Plan.tailArea (p : Plan src name) : Area :=
  if p.loc.grows then ⟨p.pos+p.payload.size,p.tail.file.len⟩ else p.tail.file

def Plan.extent (p : Plan src name) := max src.size p.tailArea.stop

def Plan.labelArea (p : Plan src name) :=
  if p.labels = p.pool then ⟨p.pos,p.payload.size⟩ else if p.tail = p.labels then p.tailArea else p.labels.file

def Plan.sections (p : Plan src name) := p.original.root.sections.map fun s =>
  if s.base == p.pool.base then {s with file := ⟨p.pos,p.payload.size⟩, va := p.va, extent := p.payload.size}
  else if s.base == p.tail.base then {s with file := p.tailArea} else s

def Plan.storage (p : Plan src name) : Writes :=
  if p.loc.grows then [(src.size,ByteArray.mk (Array.replicate (p.pos-src.size) 0)),
    (p.pos,p.payload),(p.tailArea.pos,p.tail.file.bytes src)] else [(p.pos,p.payload)]

def Plan.after (p : Plan src name) :=
  FirstPathSource.active p.original.rows p.va p.payload.size p.pool.file.len ++ [(0,p.term)]

def Plan.raw (p : Plan src name) :=
  DynamicRows.write p.original.root.f (p.original.root.named.file.bytes src) p.after

def Plan.writes (p : Plan src name) :=
  p.metadata ++ p.storage ++ [(p.original.root.named.file.pos,p.raw)]

def Plan.output (p : Plan src name) := emit src p.writes

def Plan.permitted (p : Plan src name) :=
  p.held.all (·.stop ≤ src.size) && preserves src p.held p.writes

theorem Plan.retains (p : Plan src name) (paid : p.permitted) (mem : a ∈ p.held) :
    a.bytes p.output = a.bytes src := by
  obtain ⟨bounds,allowed⟩ := Bool.and_eq_true_iff.mp paid
  exact OldStorage.emit_keeps _ _ _ _ allowed mem (of_decide_eq_true <| List.all_eq_true.mp bounds _ mem)

private def pool? (o : Removal.Original src true) := do
  let g := o.root
  let p ← g.sections[g.named.info]?
  let [sym] := g.sections.toList.filter (fun (s : Entry) => s.kind == 11) | none
  guard (p.kind == 3 && p.file == g.strings && p.file == g.linked && p.file.stop ≤ src.size &&
    sym.info == g.named.info && NeededRead.values o.rows 6 == [sym.va] &&
    NeededRead.values o.rows 5 == [p.va] && NeededRead.values o.rows 10 == [p.file.len] &&
    ((NeededRead.mapped g.programs p.va p.file.len g.pages).run.run src).toOption == some p.file)
  return p

private def directoryAreas? (src : ByteArray) := do
  let tables ← [true,false].mapM fun pg => do
    let t ← (tableSpec src pg).toOption
    return Area.mk t.pos (t.stride*t.count)
  return Area.mk 0 (format src).headerSize :: tables

/-- Reserve declared file ranges and every effective original backing of
    their allocated virtual payloads, including differently mapped aliases. -/
private def occupied? (src : ByteArray) (g : Removal.Roots) (dirs : List Area) : Option (List Area) := do
  let mut spans := dirs
  let mut memory := []
  for (s : Entry) in g.sections do
    if s.kind != 8 then spans := s.file :: spans
    if (← (g.f.read src (s.base+8) g.f.width).toOption) &&& 2 != 0 then
      memory := ⟨s.va,s.extent⟩ :: memory
  for p in g.programs do
    if p.kind != 1 then
      spans := p.file :: spans
      memory := ⟨p.va,p.extent⟩ :: memory
  return unionAreas (spans ++ fileReaders g.programs memory)

private def regions (ws : Writes) := ws.map fun (pos,b) => Area.mk pos b.size

private def protect? (src : ByteArray) (g : Removal.Roots) (rows : List Removal.Row)
    (ps : Array Entry) (targets : List Area) :=
  if g.machine == 8 then FirstPathO32.protect? src g rows ps targets
  else Removal.subscribers? src g rows targets

/-- Construct the two directory changes, the new occurrence and the transported
    section symbols together, charging the original readers for all the writes. -/
def bind? (src name : ByteArray) (o : Removal.Original src true) (pool : Entry)
    {idx pos : Nat} (loc : Location src o.root.programs idx pos (pool.file.len+name.size+1))
    (extra : List Area) : Option (Plan src name) := do
  let va := loc.va
  let g := o.root
  let f := g.f
  let table := g.named.file.bytes src
  let width := pool.file.len+name.size+1
  -- Budget padding for two rounded page edges before materializing any new storage.
  guard (pos-src.size ≤ 2 * g.pages.foldl max 0)
  let ⟨labels,elected⟩ ← (Section.stringTable src g.sections).toOption.attach
  let ⟨names,named⟩ ← ((labelDirectory src.size).run.run src).toOption.attach
  let ⟨tail,last⟩ ← (terminal g.sections pool).attach
  let tailWord ← if loc.grows then do
    let flags ← (f.read src (tail.base+8) f.width).toOption
    guard (flags &&& 2 == 0 && tail.va == 0 && tail.kind != 8 && tail.kind != 0 && tail.file.len > 0 &&
      tail.file.stop ≤ src.size && (pos+width) % max 1 tail.alignment == 0 && pos+width+tail.file.len ≤ f.limit)
    pure [f.putWord tail.base (f.rowOffset false) (pos+width)]
  else do
    guard (pos+width ≤ min src.size tail.file.pos && tail.kind != 0 && tail.kind != 8 && tail.file.len > 0)
    pure []
  let (0,term) ← (Dynamic.Named.cellAt f table o.rows.length).toOption | none
  guard (o.rows.length < table.size/(2*f.width) && va % (max 1 pool.alignment) == 0 &&
    pos % (max 1 pool.alignment) == 0 && width < f.limit)
  let directories ← directoryAreas? src
  if let .existing l .. := loc then
    guard (l.kind == 1 && l.info &&& 6 == 4 && l.file.len ≤ l.extent && l.file.stop ≤ src.size)
    let reserved ← occupied? src g directories
    guard (reserved.all (!·.overlaps ⟨pos,width⟩))
  guard ((g.named.file::directories).Pairwise fun x y => !x.overlaps y)
  let foreignSegments := g.programs.toList.filterMap fun s => if [1,6].contains s.kind then none else some s.file
  let syms ← (Dynamic.sectionSymbolFields src g.sections pool g.named.info va width (directories ++ foreignSegments)).toOption
  let head := loc.writes ++ [f.putWord pool.base (f.rowOffset false) pos,
    f.putWord pool.base (f.rowAddress false) va,f.putWord pool.base (f.rowSize false) width] ++ tailWord
  let writes := head ++ syms
  let p : Plan src name := ⟨o,pool,labels,elected,names,named,tail,last,idx,pos,loc,term,writes,[]⟩
  let explicit ← LoadMapping.originalFiles? src g.programs g.pages extra
  let target := if loc.grows then Area.mk src.size (pos-src.size+width+tail.file.len) else ⟨pos,width⟩
  let targets := g.named.file :: target :: regions writes
  let mips := g.machine == 8
  let enrolled ← protect? src g o.rows loc.programs targets
  let rowReads ← Removal.licensesStartup? src g o.rows p.after (explicit ++ enrolled)
    (processorTag := fun t => mips && Dynamic.Linkage.o32Tag t)
  let foreignSections := g.sections.toList.filterMap fun s => if s.kind == 8 then none else some s.file
  guard (preserves src (foreignSections ++ foreignSegments) head &&
    preserves src rowReads [(g.named.file.pos,p.raw)] &&
    (regions writes ++ [g.named.file]).Pairwise (fun x y => !x.overlaps y) &&
    (regions writes).all (·.stop ≤ src.size))
  let p := {p with held := explicit ++ enrolled}
  return p

/-- Every original pathname reader must have been absent before assigning the stop. -/
def original? (src name : ByteArray) := do
  let o ← Removal.original? src true
  guard (!name.isEmpty && !name.data.contains 0 && o.rows.all (fun r => r.1 != 15 && r.1 != 29))
  let views ← (ResolutionNote.inspect src).toOption
  guard (views.named.isNone && views.runtime.isEmpty)
  let pool ← pool? o
  guard ((StringPool.stored (pool.file.bytes src) name).isNone)
  return (o,pool)

/-- The old DYNAMIC root, all three enlarged tables, ordered dependencies, new
    RUNPATH and NOTE payloads are observations of the newly interpreted file. -/
def Plan.Matches (p : Plan src name) (f : Removal.Original p.output true) : Prop :=
  f.root.programs = p.programs ∧
  ((labelDirectory p.output.size).run.run p.output).toOption = some p.names ∧
  f.root.sections = p.sections ∧ p.tailArea.bytes p.output = p.tail.file.bytes src ∧
  f.root.named.file.pos = p.original.root.named.file.pos ∧
  f.root.named.file.len = p.original.root.named.file.len ∧
  f.root.runtime.va = p.original.root.runtime.va ∧ f.rows = p.after ∧
  f.tables = [p.payload,p.payload,p.payload] ∧ f.lines = p.original.lines ∧
  Removal.roleNames 29 f.tables f.rows = some [[name],[name],[name]] ∧
  ResolutionNote.state p.output = ResolutionNote.state src

instance (p : Plan src name) (f : Removal.Original p.output true) : Decidable (p.Matches f) := by
  letI : Decidable (ResolutionNote.state p.output = ResolutionNote.state src) := inferInstance
  unfold Plan.Matches
  repeat' refine @instDecidableAnd _ _ ?_ ?_
  all_goals infer_instance

def Plan.Published (p : Plan src name) := ∃ f : Removal.Original p.output true, p.Matches f

abbrev Result (src name : ByteArray) := {p : Plan src name // p.permitted ∧ p.Published}

private def qualified? (o : Removal.Original src true) (pool : Entry) (name : ByteArray)
    (extra : List Area) (loc : Location src o.root.programs idx pos (pool.file.len+name.size+1)) :
    Option (Result src name) := do
  let p ← bind? src name o pool loc extra
  if paid : p.permitted then
    let f ← Removal.original? p.output true
    if fresh : p.Matches f then return ⟨p,paid,f,fresh⟩ else none
  else none

private theorem qualified_from {src name : ByteArray} {o : Removal.Original src true} {pool : Entry}
    {idx pos : Nat} {loc : Location src o.root.programs idx pos (pool.file.len+name.size+1)} {p : Plan src name}
    (bound : bind? src name o pool loc extra = some p) (paid : p.permitted) (published : p.Published) :
    (qualified? o pool name extra loc).isSome := by
  obtain ⟨f, fresh⟩ := published
  simp [qualified?,bound,paid,f.selected,fresh]

structure Room where
  window : Area
  occupied : List Area
  held : List Area

/-- The original mapped file window must have a later file-backed section.
    Directories and declared payloads reserve positions. Enrolled initial values
    participate through byte agreement. -/
def room? (o : Removal.Original src true) (pool : Entry) (extra : List Area) (idx : Nat) : Option Room := do
  let g := o.root
  let load ← g.programs[idx]?
  let last ← terminal g.sections pool
  guard (load.kind == 1 && load.info &&& 6 == 4 && load.file.len ≤ load.extent && load.file.stop ≤ src.size &&
    last.kind != 0 && last.kind != 8 && last.file.len > 0)
  let window : Area := ⟨load.file.pos,min load.file.stop last.file.pos-load.file.pos⟩
  let (0,_) ← (Dynamic.Named.cellAt g.f (g.named.file.bytes src) o.rows.length).toOption | none
  let dirs ← directoryAreas? src
  let occupied ← occupied? src g dirs
  let explicit ← LoadMapping.originalFiles? src g.programs g.pages extra
  let held ← protect? src g o.rows g.programs [window]
  return ⟨window,occupied,explicit++held⟩

def existingAt? (src : ByteArray) (ps : Array Entry) (idx pos len : Nat) : Option (Location src ps idx pos len) := do
  let ⟨load,elected⟩ ← ps[idx]?.attach
  if fits : load.file.covers ⟨pos,len⟩ then
    if mapped : ((NeededRead.mapped ps (load.va+(pos-load.file.pos)) len).run.run src).toOption = some ⟨pos,len⟩ then
      return .existing load elected fits mapped
  none

inductive Resource where | extended | existing

def candidate? (how : Resource) (o : Removal.Original src true) (pool : Entry) (name : ByteArray)
    (extra : List Area) (idx : Nat) : Option (Result src name) := do
  let n := pool.file.len+name.size+1
  match how with
  | .extended =>
    let pos ← ExtendedLoad.start? src o.root.programs idx pool.alignment n
    let loc ← ExtendedLoad.offer? src o.root.programs idx pos n
    qualified? o pool name extra (.extended loc)
  | .existing =>
    let r ← room? o pool extra idx
    let bytes := pool.file.bytes src ++ name.push 0
    ExistingBytes.find? src bytes r.window pool.alignment r.occupied r.held fun pos => do
      let loc ← existingAt? src o.root.programs idx pos n
      qualified? o pool name extra loc

theorem candidate_extended_from {src name : ByteArray} {o : Removal.Original src true} {pool : Entry}
    {idx pos : Nat} {loc : ExtendedLoad.Offer src o.root.programs idx pos (pool.file.len+name.size+1)} {p : Plan src name}
    (start : ExtendedLoad.start? src o.root.programs idx pool.alignment (pool.file.len+name.size+1) = some pos)
    (geometry : ExtendedLoad.offer? src o.root.programs idx pos (pool.file.len+name.size+1) = some loc)
    (bound : bind? src name o pool (.extended loc) extra = some p)
    (paid : p.permitted) (published : p.Published) :
    (candidate? .extended o pool name extra idx).isSome := by
  simpa [candidate?,start,geometry] using qualified_from bound paid published

/-- A particular existing file interval suffices for the actual ordered search;
    an earlier compatible assignment may supply the result. -/
theorem candidate_existing_from {src name : ByteArray} {o : Removal.Original src true} {pool : Entry}
    {idx pos : Nat} {loc : Location src o.root.programs idx pos (pool.file.len+name.size+1)} {p : Plan src name}
    {r : Room} {bytes : ByteArray} (payload : pool.file.bytes src ++ name.push 0 = bytes)
    (room : room? o pool extra idx = some r) (positive : 0 < bytes.size)
    (inside : r.window.pos ≤ pos ∧ pos+bytes.size ≤ min r.window.stop src.size)
    (aligned : pos % max pool.alignment 1 = 0) (clear : ∀ a ∈ r.occupied, a.overlaps ⟨pos,bytes.size⟩ = false)
    (held : preserves src r.held [(pos,bytes)])
    (mapped : existingAt? src o.root.programs idx pos (pool.file.len+name.size+1) = some loc)
    (bound : bind? src name o pool loc extra = some p) (paid : p.permitted) (published : p.Published) :
    (candidate? .existing o pool name extra idx).isSome := by
  simp [candidate?,room,payload]
  apply ExistingBytes.find_of positive inside aligned clear held
  simpa [mapped] using qualified_from bound paid published

private def search (o : Removal.Original src true) (pool : Entry) (name : ByteArray) (extra : List Area) :=
  [Resource.extended,.existing].findSome? fun how =>
    (List.range o.root.programs.size).findSome? (candidate? how o pool name extra)

/-- Preserve the established public winners before searching an original backing. -/
def choose? (src name : ByteArray) (extra : List Area := []) : Option (Plan src name) := do
  let (o,pool) ← original? src name
  return (← search o pool name extra).val

theorem choose_publishes (ok : choose? src name extra = some p) : p.permitted ∧ p.Published := by
  cases inp : original? src name with
  | none => simp [choose?,inp] at ok
  | some pair =>
    obtain ⟨o,pool⟩ := pair
    cases found : search o pool name extra with
    | none => simp [choose?,inp,found] at ok
    | some r => simp [choose?,inp,found] at ok; exact ok ▸ r.property

def set? (src name : ByteArray) (force := false) :=
  Addition.setPath? src name force <|> if force then none else (choose? src name).map Plan.output

theorem set_from {o : Removal.Original src true} {pool : Entry}
    (original : original? src name = some (o,pool)) (member : idx < o.root.programs.size)
    (admitted : (candidate? how o pool name [] idx).isSome) (priorMiss : Addition.setPath? src name false = none) :
    ∃ p : Plan src name, set? src name false = some p.output ∧ p.permitted ∧ p.Published := by
  have one := List.findSome?_isSome_iff.mpr ⟨idx,List.mem_range.mpr member,admitted⟩
  have found : (search o pool name []).isSome :=
    List.findSome?_isSome_iff.mpr ⟨how,by cases how <;> simp,one⟩
  obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp found
  exact ⟨r.val, by simp [set?,priorMiss,choose?,original,hr], r.property⟩

theorem prior (ok : Addition.setPath? src name force = some b) :
    set? src name force = some b := by simp [set?,ok]

end ElfTheory.FirstPath
