import ElfTheory.Addition
import ElfTheory.FirstPathSource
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
  loc : ExtendedLoad.Offer src original.root.programs ordinal pos (pool.file.len+name.size+1)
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

def Plan.tailArea (p : Plan src name) : Area := ⟨max (p.pos+p.payload.size) p.tail.file.pos,p.tail.file.len⟩

def Plan.labelArea (p : Plan src name) :=
  if p.labels = p.pool then ⟨p.pos,p.payload.size⟩ else if p.tail = p.labels then p.tailArea else p.labels.file

def Plan.sections (p : Plan src name) := p.original.root.sections.map fun s =>
  if s.base == p.pool.base then {s with file := ⟨p.pos,p.payload.size⟩, va := p.va, extent := p.payload.size}
  else if s.base == p.tail.base then {s with file := p.tailArea} else s

def Plan.tailData (p : Plan src name) :=
  if p.pos+p.payload.size ≤ p.tail.file.pos then ByteArray.empty else p.tail.file.bytes src

theorem Plan.ordered (p : Plan src name) (s : Entry) (inside : s ∈ p.original.root.sections.toList.drop 1)
    (other : s.base ≠ p.pool.base) : max (p.pos+p.payload.size) s.file.pos ≤ p.tailArea.pos :=
  by
    change max _ _ ≤ max _ _
    have := p.last_offset s inside other
    omega

def Plan.appended (p : Plan src name) :=
  (ByteArray.mk (Array.replicate (p.pos-src.size) (0 : UInt8)) ++ p.payload) ++ p.tailData

def Plan.after (p : Plan src name) :=
  FirstPathSource.active p.original.rows p.va p.payload.size p.pool.file.len ++ [(0,p.term)]

def Plan.raw (p : Plan src name) :=
  DynamicRows.write p.original.root.f (p.original.root.named.file.bytes src) p.after

abbrev Plan.installAt (p : Plan src name) := min src.size p.pos

def Plan.writes (p : Plan src name) :=
  p.metadata ++ [(p.installAt,p.appended),(p.original.root.named.file.pos,p.raw)]

def Plan.output (p : Plan src name) := emit src p.writes

/-- The file mapper tests the interval between its first and last LOADs.
    After dlclose, pages beyond its original reservation can remain mapped. -/
def sharedMap? (ps : Array Entry) (q : Nat) : Option (Bool × Area) := do
  let loads := ps.toList.filter (·.kind == 1)
  let first :: rest := loads | none
  guard (loads.all fun r => r.va%q == r.file.pos%q)
  let last := rest.getLastD first
  let fileEnd := fun (r : Entry) => (r.va+r.file.len+q-1)/q
  let memEnd := fun (r : Entry) => (r.va+r.extent+q-1)/q
  let reserve := memEnd last
  let high := loads.foldl (fun n r => max n (memEnd r)) reserve
  let abut := (loads.zip rest).all fun (a,b) => fileEnd a == b.va/q
  return (abut || fileEnd first ≤ last.va/q,⟨reserve,high-reserve⟩)

def preservesMap (old more : Array Entry) (q : Nat) :=
  (sharedMap? old q).all fun (admitted,left) => (sharedMap? more q).any fun (ok,remains) =>
    (!admitted || ok) && (remains.len == 0 || left.covers remains)

def Plan.sharedObject (p : Plan src name) :=
  let o := p.original
  (o.root.f.read src 16 2).toOption == some 3 &&
    (NeededRead.values o.rows 0x6ffffffb).getLastD 0 &&& 0x08000000 == 0

def Plan.libraryPages (p : Plan src name) :=
  !p.sharedObject || pageSizes.all (preservesMap p.original.root.programs p.programs)

def Plan.permitted (p : Plan src name) :=
  p.libraryPages && (p.held.all (·.stop ≤ src.size) && preserves src p.held p.writes)

theorem Plan.retains (p : Plan src name) (paid : p.permitted) (mem : a ∈ p.held) :
    a.bytes p.output = a.bytes src := by
  obtain ⟨bounds,allowed⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp paid).2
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

private def regions (ws : Writes) := ws.map fun (pos,b) => Area.mk pos b.size

private def directories? (src : ByteArray) := do
  let tables ← [true,false].mapM fun pg => do
    let t ← (tableSpec src pg).toOption
    return Area.mk t.pos (t.stride*t.count)
  return Area.mk 0 (format src).headerSize :: tables

/-- Construct the two directory changes, the new occurrence and the transported
    section symbols together, charging the original readers for all the writes. -/
def bind? (src name : ByteArray) (o : Removal.Original src true) (pool : Entry)
    {idx pos : Nat} (loc : ExtendedLoad.Offer src o.root.programs idx pos (pool.file.len+name.size+1))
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
  let flags ← (f.read src (tail.base+8) f.width).toOption
  guard (flags &&& 2 == 0 && tail.va == 0 && tail.kind != 8 && tail.kind != 0 && tail.file.len > 0 &&
    tail.file.stop ≤ src.size && (pos+width ≤ tail.file.pos ||
      ((pos+width) % max 1 tail.alignment == 0 && pos+width+tail.file.len ≤ f.limit)))
  let (0,term) ← (Dynamic.Named.cellAt f table o.rows.length).toOption | none
  guard (o.rows.length < table.size/(2*f.width) && va % (max 1 pool.alignment) == 0 &&
    pos % (max 1 pool.alignment) == 0 && width < f.limit)
  let directories ← directories? src
  guard ((g.named.file::directories).Pairwise fun x y => !x.overlaps y)
  let foreignSegments := g.programs.toList.filterMap fun s => if [1,6].contains s.kind then none else some s.file
  let syms ← (Dynamic.sectionSymbolFields src g.sections pool g.named.info va width (directories ++ foreignSegments)).toOption
  guard (preserves src [tail.file] syms)
  let head := loc.writes ++ [f.putWord pool.base (f.rowOffset false) pos,
    f.putWord pool.base (f.rowAddress false) va,f.putWord pool.base (f.rowSize false) width,
    f.putWord tail.base (f.rowOffset false) (max (pos+width) tail.file.pos)]
  let writes := head ++ syms
  let p : Plan src name := ⟨o,pool,labels,elected,names,named,tail,last,idx,pos,loc,term,writes,[]⟩
  let explicit ← LoadMapping.originalFiles? src g.programs g.pages extra
  let targets := regions writes ++ [g.named.file,⟨p.installAt,pos-src.size+width+(if pos+width ≤ tail.file.pos then 0 else tail.file.len)⟩]
  let mips := g.machine == 8
  let enrolled ← if mips then FirstPathO32.protect? src g o.rows loc.programs targets
    else Removal.subscribers? src g o.rows targets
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

theorem Plan.published_mapper (p : Plan src name) (paid : p.permitted) (result : p.Published)
    (library : p.sharedObject) (world : q ∈ pageSizes) :
    ∃ f : Removal.Original p.output true, Removal.original? p.output true = some f ∧
      preservesMap p.original.root.programs f.root.programs q := by
  obtain ⟨f,h⟩ := result
  have maps := (Bool.and_eq_true_iff.mp paid).1
  simp only [Plan.libraryPages,library,Bool.not_true,Bool.false_or] at maps
  exact ⟨f,f.selected,by rw [h.1]; exact List.all_eq_true.mp maps q world⟩

abbrev Result (src name : ByteArray) := {p : Plan src name // p.permitted ∧ p.Published}

private def gap? (src : ByteArray) (o : Removal.Original src true) (pool : Entry) (width idx : Nat) (extra : List Area) : Option Nat := do
  let g := o.root
  guard ((g.f.read src 16 2).toOption == some 3)
  let p ← g.programs[idx]?
  guard (p.kind == 1 && p.info &&& 6 == 4 && p.file.len == p.extent)
  let tail ← terminal g.sections pool
  let full : Area := ⟨0,src.size⟩
  let held ← Removal.subscribers? src g o.rows [full]
  let explicit ← LoadMapping.originalFiles? src g.programs g.pages extra
  let dirs ← directories? src
  let live := g.sections.toList.filterMap fun s => if s.kind == 8 then none else some s.file
  let used := dirs ++ live ++ g.programs.toList.map (·.file) ++ held ++ explicit
  let offer := firstFree (unionAreas used) p.file.stop pool.alignment
  let short := offer width
  let (pos,size) := if short+width ≤ tail.file.pos then (short,width) else (offer (width+tail.file.len),width+tail.file.len)
  guard (pos+size ≤ src.size && (src.extract pos (pos+size)).data.all (· == 0))
  return pos

/-- Old EOF supply remains first across the entire directory. The in-file
    supply charges the occupied intervals and the original mapped subscribers. -/
def position? (o : Removal.Original src true) (pool : Entry) (size idx : Nat)
    (extra : List Area) (inFile : Bool) :=
  if inFile then gap? src o pool size idx extra else ExtendedLoad.start? src o.root.programs idx pool.alignment size

def candidate? (o : Removal.Original src true) (pool : Entry) (name : ByteArray)
    (extra : List Area) (idx : Nat) (inFile := false) : Option (Result src name) := do
  let pos ← position? o pool (pool.file.len+name.size+1) idx extra inFile
  let loc ← ExtendedLoad.offer? src o.root.programs idx pos (pool.file.len+name.size+1)
  let p ← bind? src name o pool loc extra
  if paid : p.permitted then
    let f ← Removal.original? p.output true
    if fresh : p.Matches f then return ⟨p,paid,f,fresh⟩ else none
  else none

private def findAt? (o : Removal.Original src true) (pool : Entry) (name : ByteArray) (extra : List Area) (inFile : Bool) :=
  (List.range o.root.programs.size).findSome? fun i => candidate? o pool name extra i inFile

private def attempts (o : Removal.Original src true) (pool : Entry) (name : ByteArray) (extra : List Area) :=
  findAt? o pool name extra false <|> findAt? o pool name extra true

theorem candidate_from {src name : ByteArray} {o : Removal.Original src true} {pool : Entry}
    {idx pos : Nat} {loc : ExtendedLoad.Offer src o.root.programs idx pos (pool.file.len+name.size+1)} {p : Plan src name}
    (start : position? o pool (pool.file.len+name.size+1) idx extra inFile = some pos)
    (geometry : ExtendedLoad.offer? src o.root.programs idx pos (pool.file.len+name.size+1) = some loc)
    (bound : bind? src name o pool loc extra = some p)
    (paid : p.permitted) (published : p.Published) :
    (candidate? o pool name extra idx inFile).isSome := by
  obtain ⟨f, fresh⟩ := published
  simp [candidate?,start,geometry,bound,paid,f.selected,fresh]

/-- Try the first qualified supply after the resident path choices have refused. -/
def choose? (src name : ByteArray) (extra : List Area := []) : Option (Plan src name) := do
  let (o,pool) ← original? src name
  let selected ← attempts o pool name extra
  return selected.val

theorem choose_publishes (ok : choose? src name extra = some p) : p.permitted ∧ p.Published := by
  cases inp : original? src name with
  | none => simp [choose?,inp] at ok
  | some pair =>
    obtain ⟨o,pool⟩ := pair
    cases found : attempts o pool name extra with
    | none => simp [choose?,inp,found] at ok
    | some r => simp [choose?,inp,found] at ok; exact ok ▸ r.property

def set? (src name : ByteArray) (force := false) :=
  Addition.setPath? src name force <|> if force then none else (choose? src name).map Plan.output

theorem set_from {o : Removal.Original src true} {pool : Entry}
    (original : original? src name = some (o,pool)) (member : idx < o.root.programs.size)
    (admitted : (candidate? o pool name [] idx inFile).isSome) (priorMiss : Addition.setPath? src name false = none) :
    ∃ p : Plan src name, set? src name false = some p.output ∧ p.permitted ∧ p.Published := by
  have selected : (findAt? o pool name [] inFile).isSome :=
    List.findSome?_isSome_iff.mpr ⟨idx,List.mem_range.mpr member,admitted⟩
  have found : (attempts o pool name []).isSome := by
    cases h : findAt? o pool name [] false with
    | some r => simp [attempts,h]
    | none => cases inFile <;> simp_all [attempts]
  obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp found
  exact ⟨r.val, by simp [set?,priorMiss,choose?,original,hr], r.property⟩

theorem prior (ok : Addition.setPath? src name force = some b) :
    set? src name force = some b := by simp [set?,ok]

end ElfTheory.FirstPath
