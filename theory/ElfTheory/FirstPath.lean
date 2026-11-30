import ElfTheory.Addition
import ElfTheory.FirstPathSource
import ElfTheory.ExtendedLoad
import ElfTheory.FirstPathO32
import Editor.SectionSymbols

namespace ElfTheory.FirstPath
open Editor Editor.Header
open FirstPathSource (Role)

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

/-- A new library alias changes its own SONAME. The selected program has no interpreter
    registration, and each existing search-path reader must already decode on the original. -/
def libraryGrant (o : Removal.Original src true) (_table : Entry) :=
  (o.root.f.read src 16 2).toOption == some 3 && o.root.programs.all (·.kind != 3) &&
  [15,29].all fun k => (Removal.roleNames k o.tables o.rows).isSome

def indexFor (o : Removal.Original src true) (pool : Entry) :=
  max ((o.root.strings.map (·.len)).getD 0) pool.file.len

private abbrev extendPool := FirstPathSource.extend

/-- A new spelling and one new occurrence in the original DYNAMIC table. The chosen
    LOAD supplies the virtual address of the retained pool and its appended name. -/
structure Plan (src name : ByteArray) (role := Role.path) where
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
  loc : ExtendedLoad.Offer src original.root.programs ordinal pos (indexFor original pool+name.size+1)
  detached : Option (Entry × Area)
  term : Nat
  metadata : Writes
  held : List Area
  granted : role = Role.soname → libraryGrant original pool = true

theorem Plan.last_offset (p : Plan src name role) (row : Entry)
    (inside : row ∈ p.original.root.sections.toList.drop 1) (kept : row.base ≠ p.pool.base) :
    row.file.pos ≤ p.tail.file.pos := by
  let xs := ((p.original.root.sections.toList.drop 1).filter (·.base != p.pool.base)).reverse
  have mem : row ∈ xs := List.mem_reverse.mpr (List.mem_filter.mpr ⟨inside,by simpa using kept⟩)
  have elected : xs.maxOn? (·.file.pos) = some p.tail := p.tailRoot
  have h := List.le_apply_get_maxOn?_of_mem (f := fun r : Entry => r.file.pos) mem
  simpa only [elected,Option.get_some] using h

abbrev Plan.va (p : Plan src name role) := p.loc.va
abbrev Plan.programs (p : Plan src name role) := p.loc.programs

def Plan.payload (p : Plan src name role) := extendPool (p.pool.file.bytes src) (indexFor p.original p.pool) name

def Plan.tailArea (p : Plan src name role) : Area := ⟨max (p.pos+p.payload.size) p.tail.file.pos,p.tail.file.len⟩

def Plan.labelArea (p : Plan src name role) :=
  if p.labels = p.pool then ⟨p.pos,p.payload.size⟩ else if p.tail = p.labels then p.tailArea else p.labels.file

def Plan.sections (p : Plan src name role) := p.original.root.sections.map fun s =>
  if s.base == p.pool.base then {s with file := ⟨p.pos,p.payload.size⟩, va := p.va, extent := p.payload.size}
  else if s.base == p.tail.base then {s with file := p.tailArea}
  else match p.detached with
    | some (d,a) => if s.base == d.base then {s with file := a, extent := a.len} else s
    | none => s

def Plan.tailData (p : Plan src name role) :=
  if p.pos+p.payload.size ≤ p.tail.file.pos then ByteArray.empty else p.tail.file.bytes src

theorem Plan.ordered (p : Plan src name role) (s : Entry) (inside : s ∈ p.original.root.sections.toList.drop 1)
    (other : s.base ≠ p.pool.base) : max (p.pos+p.payload.size) s.file.pos ≤ p.tailArea.pos :=
  by
    change max _ _ ≤ max _ _
    have := p.last_offset s inside other
    omega

def Plan.appended (p : Plan src name role) :=
  (ByteArray.mk (Array.replicate (p.pos-src.size) (0 : UInt8)) ++ p.payload) ++ p.tailData

def Plan.after (p : Plan src name role) :=
  FirstPathSource.active p.original.rows p.va p.payload.size (indexFor p.original p.pool) role ++ [(0,p.term)]

def Plan.raw (p : Plan src name role) :=
  DynamicRows.write p.original.root.f (p.original.root.named.file.bytes src) p.after

abbrev Plan.installAt (p : Plan src name role) := min src.size p.pos

def Plan.funding (p : Plan src name role) : Writes :=
  p.metadata ++ [(p.installAt,p.appended)] ++ p.detached.toList.map fun (d,a) =>
    (a.pos,extendPool (d.file.bytes src) (indexFor p.original p.pool) name)

def Plan.writes (p : Plan src name role) :=
  p.funding ++ [(p.original.root.named.file.pos,p.raw)]

def Plan.output (p : Plan src name role) := emit src p.writes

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

def Plan.sharedObject (p : Plan src name role) :=
  let o := p.original
  (o.root.f.read src 16 2).toOption == some 3 &&
    (NeededRead.values o.rows 0x6ffffffb).getLastD 0 &&& 0x08000000 == 0

def Plan.libraryPages (p : Plan src name role) :=
  !p.sharedObject || pageSizes.all (preservesMap p.original.root.programs p.programs)

def Plan.permitted (p : Plan src name role) :=
  p.libraryPages && (p.held.all (·.stop ≤ src.size) && preserves src p.held p.writes)

theorem Plan.retains (p : Plan src name role) (paid : p.permitted) (mem : a ∈ p.held) :
    a.bytes p.output = a.bytes src := by
  obtain ⟨bounds,allowed⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp paid).2
  exact OldStorage.emit_keeps _ _ _ _ allowed mem (of_decide_eq_true <| List.all_eq_true.mp bounds _ mem)

private def pool? (o : Removal.Original src true) := do
  let g := o.root
  let p ← g.sections[g.named.info]?
  let [sym] := g.sections.toList.filter (fun (s : Entry) => s.kind == 11) | none
  guard (p.kind == 3 && p.file == g.linked && p.file.stop ≤ src.size &&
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

private def held? (src : ByteArray) (o : Removal.Original src true) (ps : Array Entry) (targets extra : List Area) := do
  let g := o.root
  let file ← LoadMapping.originalFiles? src g.programs g.pages extra
  let readers ← if g.machine == 8 then FirstPathO32.protect? src g o.rows ps targets
    else Removal.subscribers? src g o.rows targets
  return file ++ readers

/-- Construct the two directory changes, the new occurrence and the transported
    section symbols together, charging the original readers for all the writes. -/
def bind? (src name : ByteArray) (o : Removal.Original src true) (pool : Entry)
    {idx pos : Nat} (loc : ExtendedLoad.Offer src o.root.programs idx pos (indexFor o pool+name.size+1))
    (extra : List Area) (role := Role.path) : Option (Plan src name role) := do
  let va := loc.va
  let g := o.root
  let f := g.f
  let table := g.named.file.bytes src
  let width := indexFor o pool+name.size+1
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
  let (fields,syms) ← (Dynamic.sectionBinding src g.sections pool g.named.info pos va width (directories ++ foreignSegments)).toOption
  guard (preserves src [tail.file] syms)
  let detached ← if g.strings.all (· == pool.file) then pure (none,[]) else do
    let [(d,di)] := g.sections.toList.zipIdx.filter fun (s,_) => s.kind == 3 && some s.file == g.strings | none
    guard (d.va == 0 && ((← (f.read src (d.base+8) f.width).toOption) &&& 2) == 0 && d.base != tail.base)
    let endTail := if pos+width ≤ tail.file.pos then src.size else max src.size (pos+width+tail.file.len)
    guard (endTail+width ≤ f.limit && endTail % max 1 d.alignment == 0)
    let (ds,sy) ← (Dynamic.sectionBinding src g.sections d di endTail 0 width (directories ++ foreignSegments)).toOption
    pure (some (d,⟨endTail,width⟩),ds ++ sy)
  let head := loc.writes ++ fields ++ [f.putWord tail.base (f.rowOffset false) (max (pos+width) tail.file.pos)] ++ detached.2
  let writes := head ++ syms
  let some grant := (if h : role = Role.soname → libraryGrant o pool = true then some (PLift.up h) else none) | none
  let p : Plan src name role := ⟨o,pool,labels,elected,names,named,tail,last,idx,pos,loc,detached.1,term,writes,[],grant.down⟩
  let targets := regions writes ++ [g.named.file,⟨p.installAt,p.appended.size⟩] ++ p.detached.toList.map Prod.snd
  let mips := g.machine == 8
  let held ← held? src o loc.programs targets extra
  let rowReads ← Removal.licensesStartup? src g o.rows p.after held
    (processorTag := fun t => mips && Dynamic.Linkage.o32Tag t)
  let foreignSections := g.sections.toList.filterMap fun s => if s.kind == 8 then none else some s.file
  guard (preserves src (foreignSections ++ foreignSegments) head &&
    preserves src rowReads [(g.named.file.pos,p.raw)] &&
    (regions writes ++ [g.named.file]).Pairwise (fun x y => !x.overlaps y) &&
    (regions writes).all (·.stop ≤ src.size))
  let p := {p with held := held}
  return p

/-- Every original pathname reader must have been absent before assigning the stop. -/
def original? (src name : ByteArray) (role := Role.path) := do
  let o ← Removal.original? src true
  guard (!name.isEmpty && !name.data.contains 0 && o.rows.all (fun r => r.1 != role.tag && (role != Role.path || r.1 != 15)))
  let views ← (ResolutionNote.inspect src).toOption
  guard (views.named.isNone && views.runtime.isEmpty)
  let pool ← pool? o
  return (o,pool)

/-- The old DYNAMIC root, all three enlarged tables, ordered dependencies, new
    RUNPATH and NOTE payloads are observations of the newly interpreted file. -/
def Plan.Matches (p : Plan src name role) (f : Removal.Original p.output true) : Prop :=
  f.root.programs = p.programs ∧
  ((labelDirectory p.output.size).run.run p.output).toOption = some p.names ∧
  f.root.sections = p.sections ∧ p.tailArea.bytes p.output = p.tail.file.bytes src ∧
  f.root.named.file.pos = p.original.root.named.file.pos ∧
  f.root.named.file.len = p.original.root.named.file.len ∧
  f.root.named.va = p.original.root.named.va ∧ f.rows = p.after ∧
  f.tables = p.original.tables.map (extendPool · (indexFor p.original p.pool) name) ∧
  f.lines = p.original.lines ∧
  Removal.roleNames role.tag f.tables f.rows = some [[name],[name],[name]] ∧
  ResolutionNote.state p.output = ResolutionNote.state src

instance (p : Plan src name role) (f : Removal.Original p.output true) : Decidable (p.Matches f) := by
  letI : Decidable (ResolutionNote.state p.output = ResolutionNote.state src) := inferInstance
  unfold Plan.Matches
  repeat' refine @instDecidableAnd _ _ ?_ ?_
  all_goals infer_instance

def Plan.Published (p : Plan src name role) := ∃ f : Removal.Original p.output true, p.Matches f

theorem Plan.preserved_search (p : Plan src name Role.soname) (published : p.Published)
    (k : Nat) (member : k = 15 ∨ k = 29) :
    ∃ f : Removal.Original p.output true, Removal.original? p.output true = some f ∧
      ∃ lines, Removal.roleNames k p.original.tables p.original.rows = some lines ∧
        Removal.roleNames k f.tables f.rows = some lines := by
  obtain ⟨f,m⟩ := published
  obtain ⟨_,_,_,_,_,_,_,rows,tables,_,_,_⟩ := m
  have old := p.granted rfl
  simp only [libraryGrant,Bool.and_eq_true_iff,List.all_eq_true] at old
  have h : k ∈ [15,29] := by simpa using member
  obtain ⟨lines,read⟩ := Option.isSome_iff_exists.mp (old.2 k h)
  refine ⟨f,f.selected,lines,read,?_⟩
  rw [rows,tables]
  exact FirstPathSource.retained p.original.scan read (by rcases member with rfl | rfl <;> decide) p.va p.payload.size (indexFor p.original p.pool) p.term name

theorem Plan.published_mapper (p : Plan src name role) (paid : p.permitted) (result : p.Published)
    (library : p.sharedObject) (world : q ∈ pageSizes) :
    ∃ f : Removal.Original p.output true, Removal.original? p.output true = some f ∧
      preservesMap p.original.root.programs f.root.programs q := by
  obtain ⟨f,h⟩ := result
  have maps := (Bool.and_eq_true_iff.mp paid).1
  simp only [Plan.libraryPages,library,Bool.not_true,Bool.false_or] at maps
  exact ⟨f,f.selected,by rw [h.1]; exact List.all_eq_true.mp maps q world⟩

private theorem okRead {e : Except String α} (ok : e.toOption = some v) : e = .ok v := by cases e <;> simp_all [Except.toOption]

/-- Original tape, format and C-string capacity for the geometry supplied to the
    first-name operation. Projecting the new directories elects the root g. -/
def Plan.ready (p : Plan src name role) (g : Removal.Roots) (size : Nat) :=
  let o := p.original
  let a := o.root.named.file
  let f := o.root.f
  g.programs = p.programs ∧ g.sections = p.sections ∧ g.named.file = a ∧ g.named.va = o.root.named.va ∧
    g.f.wide = f.wide ∧ g.f.big = f.big ∧ a.stop ≤ size ∧ (a.bytes src).size = a.len ∧
    o.rows.length < (a.bytes src).size/(2*f.width) ∧ (Dynamic.Named.cellAt f (a.bytes src) o.rows.length).toOption = some (0,p.term) ∧
    p.va < 256^f.width ∧ p.payload.size < 256^f.width ∧ indexFor o p.pool < 256^f.width ∧
    o.tables.length = 3 ∧ (∀ t ∈ o.tables, t.size ≤ indexFor o p.pool) ∧ NeededRead.values o.rows role.tag = [] ∧ 0 ∉ name.data

instance (p : Plan src name role) (g : Removal.Roots) (size : Nat) : Decidable (p.ready g size) := by
  dsimp only [Plan.ready]
  repeat' refine @instDecidableAnd _ _ ?_ ?_
  all_goals infer_instance

/-- Interpret the published directories on the scheduled writes. Derive the rows and
    indexed names from the original row tape and the independently funded string tables. -/
def Plan.certificate? (p : Plan src name role) : Option {_u : Unit // p.Published} := do
  let base := emit src p.funding
  let file := View.schedule src p.funding
  have source : file = View.source base := View.schedule_eq ..
  let final := file.write (p.original.root.named.file.pos,p.raw)
  have finalEq : final = View.source p.output := by
    simp only [final,source,base,View.write_source,Plan.output,Plan.writes,Header.emit,List.foldl_append,List.foldl_cons,List.foldl_nil]
  let project {α} (q : Acquisition.Query α) : {x // q.run p.output = x} := ⟨q.run final,by rw [finalEq]⟩
  let size := file.size
  let a := p.original.root.named.file
  let ⟨d,hd⟩ := project (Removal.roots size true).run
  let ⟨g,hg⟩ ← d.toOption.attach
  let ⟨r,hr⟩ := project (Removal.pools g (Removal.key p.after)).run
  let ⟨ts,ht⟩ ← r.toOption.attach
  let ⟨labels,hl⟩ := project (labelDirectory size).run
  let ⟨tail,htail⟩ := project (.bytes p.tailArea .done)
  let ⟨notes,hn⟩ := project (ResolutionNote.noteState size)
  let eligible : Prop := p.ready g size ∧ labels.toOption = some p.names ∧ tail = p.tail.file.bytes src ∧
    ts = p.original.tables.map (extendPool · (indexFor p.original p.pool) name) ∧ notes = ResolutionNote.state src
  letI : Decidable eligible := by
    dsimp only [eligible]
    repeat' refine @instDecidableAnd _ _ ?_ ?_
    all_goals infer_instance
  if h : eligible then
    let ⟨paid,lab,last,tables,note⟩ := h
    let ⟨progs,sections,area,runtime,wide,big,bound,oldSize,room,next,vaFit,lenFit,idxFit,count,limits,absent,clean⟩ := paid
    have same {a b : Header.Format} (w : a.wide = b.wide) (e : a.big = b.big) : a = b := by cases a; cases b; simp_all
    have ⟨bytes,scan⟩ := FirstPathSource.row_bytes p.original.scan room (okRead next) ⟨vaFit,lenFit,idxFit⟩ role
    have width : p.raw.size = a.len := bytes.trans oldSize
    have scanned : DynamicRows.scan g.f p.raw = .ok p.after := same wide big ▸ scan
    have dep : Removal.names ts p.after = some p.original.lines := tables ▸
      FirstPathSource.retained p.original.scan p.original.nameRead (by cases role <;> decide) p.va p.payload.size _ p.term name
    have requested : Removal.roleNames role.tag ts p.after = some [[name],[name],[name]] := tables ▸
      FirstPathSource.requested p.original.scan absent clean limits count p.va p.payload.size p.term
    have wire : (a.bytes p.output = p.raw) ∧ p.output.size = size := by
      have ⟨copy,length⟩ := OldStorage.copy_window base p.raw a.pos
      have fit : a.pos+p.raw.size ≤ base.size := by simpa only [width,Area.stop,source,View.source_size] using (show a.stop ≤ file.size from bound)
      have pos : a.pos ≤ base.size := by omega
      simp only [Nat.min_eq_left pos,Nat.max_eq_left fit] at copy length
      simpa only [Plan.output,Plan.writes,Header.emit,List.foldl_append,List.foldl_cons,List.foldl_nil,
        Area.bytes,Area.stop,←width,size,source,View.source_size,base,a] using And.intro copy length
    let fresh : Removal.Original p.output true :=
      ⟨g,p.after,ts,p.original.lines,wire.2 ▸ hd.trans (okRead hg),by rw [area,wire.1,scanned],hr.trans (okRead ht),dep⟩
    return ⟨(),fresh,progs,wire.2 ▸ (congrArg Except.toOption hl).trans lab,sections,htail.trans last,
      congrArg Area.pos area,congrArg Area.len area,runtime,rfl,tables,rfl,requested,by change (ResolutionNote.noteState p.output.size).run p.output = _; rw [wire.2,hn,note]⟩
  else none

abbrev Result (src name : ByteArray) (role := Role.path) := {p : Plan src name role // p.permitted ∧ p.Published}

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

/-- Original file and memory size bytes by significance. If enrollment fails, zero
    elects the incumbent position; the complete binder independently requires its readers. -/
def extentMask (o : Removal.Original src true) (p : Entry) (extra : List Area) : Nat := Id.run do
  let g := o.root
  let words := [g.f.rowSize true,g.f.memorySize].map fun n => Area.mk (p.base+n) g.f.width
  let some held := held? src o g.programs words extra | return 0
  let segments := g.programs.toList.filterMap fun s => if [1,6].contains s.kind then none else some s.file
  let sections := g.sections.toList.filterMap fun s => if s.kind == 8 then none else some s.file
  return g.f.observedWordMask words (held ++ segments ++ sections)

abbrev matchesExtent := Editor.Header.extentMatches

/-- Old EOF supply remains first across the entire directory. The in-file
    supply charges the occupied intervals and the original mapped subscribers. -/
def position? (o : Removal.Original src true) (pool : Entry) (size idx : Nat)
    (extra : List Area) (inFile : Bool) : Option Nat := do
  if inFile then return ← gap? src o pool size idx extra
  let g := o.root
  let align := max pool.alignment 1
  let floor ← ExtendedLoad.start? src g.programs idx align size
  let p ← g.programs[idx]?
  let agrees := matchesExtent p (extentMask o p extra) size
  if agrees floor then return floor
  let atIndex := fun i => floor+(i+1)*align
  let accept := fun i => agrees (atIndex i) && (ExtendedLoad.offer? src g.programs idx (atIndex i) size).isSome
  return atIndex (← (0...((src.size+2*g.pages.foldl max 0-floor)/align)).iter.find? accept)

def candidate? (o : Removal.Original src true) (pool : Entry) (name : ByteArray)
    (extra : List Area) (idx : Nat) (inFile := false) (role := Role.path) : Option (Result src name role) := do
  let pos ← position? o pool (indexFor o pool+name.size+1) idx extra inFile
  let loc ← ExtendedLoad.offer? src o.root.programs idx pos (indexFor o pool+name.size+1)
  let p ← bind? src name o pool loc extra role
  if paid : p.permitted then
    let proof ← p.certificate?
    return ⟨p,paid,proof.property⟩
  else none

private def findAt? (o : Removal.Original src true) (pool : Entry) (name : ByteArray) (extra : List Area) (inFile : Bool) (role := Role.path) :=
  (List.range o.root.programs.size).findSome? fun i => candidate? o pool name extra i inFile role

private def attempts (o : Removal.Original src true) (pool : Entry) (name : ByteArray) (extra : List Area) (role := Role.path) :=
  findAt? o pool name extra false role <|> findAt? o pool name extra true role

theorem candidate_from {src name : ByteArray} {o : Removal.Original src true} {pool : Entry}
    {idx pos : Nat} {loc : ExtendedLoad.Offer src o.root.programs idx pos (indexFor o pool+name.size+1)} {p : Plan src name role}
    (start : position? o pool (indexFor o pool+name.size+1) idx extra inFile = some pos)
    (geometry : ExtendedLoad.offer? src o.root.programs idx pos (indexFor o pool+name.size+1) = some loc)
    (bound : bind? src name o pool loc extra role = some p)
    (paid : p.permitted) (certified : p.certificate?.isSome) :
    (candidate? o pool name extra idx inFile role).isSome := by
  obtain ⟨proof,found⟩ := Option.isSome_iff_exists.mp certified
  simp [candidate?,start,geometry,bound,paid,found]

/-- Try the first qualified supply after the resident path choices have refused. -/
def choose? (src name : ByteArray) (extra : List Area := []) (role := Role.path) : Option (Plan src name role) := do
  let (o,pool) ← original? src name role
  let selected ← attempts o pool name extra role
  return selected.val

theorem choose_publishes (ok : choose? src name extra role = some p) : p.permitted ∧ p.Published := by
  cases inp : original? src name role with
  | none => simp [choose?,inp] at ok
  | some pair =>
    obtain ⟨o,pool⟩ := pair
    cases found : attempts o pool name extra role with
    | none => simp [choose?,inp,found] at ok
    | some r => simp [choose?,inp,found] at ok; exact ok ▸ r.property

abbrev VersionInputs := ByteArray × List ByteArray × List ByteArray × List (Nat × ByteArray)

private structure VersionBinding where
  pointer : Nat
  declared : Entry
  active : Area
  meaning : VersionInputs

/-- Source and fresh readers use their own mapped version address. The tested alternate
    holds the complete version, hash and symbol declarations and their bounded names. -/
private def versions? (o : Removal.Original src) : Option VersionBinding := do
  let g := o.root
  let [((_,va),i)] := o.rows.zipIdx.filter (fun r => r.1.1 == 0x6ffffff0) | none
  let [tab] := g.sections.toList.filter (·.kind == 0x6fffffff) | none
  let some sym := g.sections[tab.info]? | none
  guard (sym.kind == 11 && NeededRead.values o.rows 6 == [sym.va] && NeededRead.values o.rows 11 == [24] &&
    tab.file.len == 2*(sym.file.len/24) && tab.file.stop ≤ src.size && tab.file.len != 0)
  let mapped := fun v => ((NeededRead.mapped g.programs v tab.file.len g.pages).run.run src).toOption
  let active ← mapped va
  guard (active.stop ≤ src.size && (← mapped tab.va) == tab.file)
  let layout ← VersionOwners.Runtime.route src
  let (names,_) ← ((PoolUses.query src.size layout).run src).toOption
  let owners ← (layout.refs.filter (·.role == .owner)).mapM (·.name src)
  let declarations := g.sections.toList.filterMap fun s =>
    if [4,5,9,11,0x6ffffff6,0x6ffffffd,0x6ffffffe].contains s.kind then some (s.kind,s.file.bytes src) else none
  return ⟨g.named.file.pos + (2*i+1)*g.f.width,tab,active,active.bytes src,names,owners,declarations⟩

def versionInputs? (src : ByteArray) : Option VersionInputs := do
  return (← versions? (← Removal.original? src)).meaning

def VersionResult (src out name : ByteArray) (force : Bool) :=
  (∃ (o : Removal.Original src) (f : Removal.Original out) (before : List (List ByteArray)),
    (Addition.pathSelection force).read o = some before ∧
    Removal.roleNames (Addition.pathSelection force).tag f.tables f.rows = some (before.map (·.dropLast ++ [name])) ∧
    NeededRead.values f.rows (if force then 29 else 15) = [] ∧ f.lines = o.lines ∧
    ResolutionNote.state out = ResolutionNote.state src) ∧
  (∃ v, versionInputs? src = some v ∧ versionInputs? out = some v) ∧
  ∃ (o : Removal.Original src) (ws : Writes) (kept : List Area), out = emit src ws ∧
    Removal.subscribers? src o.root (o.rows.filter fun r => r.1 != 0x6ffffff0) (CacheEdit.targets ws) = some kept ∧
    ∀ a ∈ kept, a.bytes out = a.bytes src

/-- Rebind to an existing equal version table before invoking the ordinary row inverse.
    Only the dependent version source can move. Its independent physical subscribers
    from the author's file participate in the complete joined assignment. -/
def alternatePath? (src name : ByteArray) (force : Bool) : Option {out // VersionResult src out name force} := do
  guard (Addition.changesPath? src name force == some true)
  let o ← Removal.original? src
  guard (o.rows.any fun r => r.1 == 15 || r.1 == 29)
  let ⟨old,orig⟩ ← (versions? o).attach
  guard (old.active != old.declared.file && old.active.bytes src == old.declared.file.bytes src)
  let pivot := (old.pointer,o.root.f.encode old.declared.va o.root.f.width)
  let mid := emit src [pivot]
  let m ← Removal.original? mid
  let held ← Removal.protected? src o.root o.rows m.rows false
  guard (preserves src (o.routing ++ held) [pivot] && Addition.changesPath? mid name force == some true)
  let s := Addition.pathSelection force
  let .isTrue link := (inferInstance : Decidable
    (s.read o = s.read m ∧ m.lines = o.lines ∧ ResolutionNote.state mid = ResolutionNote.state src)) | none
  let schedule ← Addition.pathSchedule? mid name force (Addition.direct? mid name force)
  let joined := pivot :: schedule.val
  let ⟨fixed,original⟩ ← (Removal.subscribers? src o.root (o.rows.filter fun r => r.1 != 0x6ffffff0) (CacheEdit.targets joined)).attach
  let out := emit src joined
  let f ← Removal.original? out
  let ⟨fresh,observed⟩ ← (versions? f).attach
  if paid : (∀ a ∈ fixed, a.stop ≤ src.size) ∧ preserves src fixed joined ∧ fresh.meaning = old.meaning then
    return ⟨out, by
      have requested := schedule.property
      have notes := requested.notes
      obtain ⟨m',f',before,_,_,_,seen,arrived,frame,lines,_⟩ := requested
      cases Option.some.inj (m'.selected.symm.trans m.selected)
      refine ⟨o,f',before,link.1.trans seen,arrived,?_,lines.trans link.2.1,notes.trans link.2.2⟩
      cases force <;> simp only [Addition.pathSelection,Addition.Selection.pathFrame,Bool.and_eq_true] at frame <;> simpa using frame.1.1,
      ⟨old.meaning,by simp [versionInputs?,o.selected,orig],by simp [versionInputs?,f.selected,observed,paid.2.2]⟩,
      o,joined,fixed,rfl,original,fun a h => OldStorage.emit_keeps _ _ _ _ paid.2.1 h (paid.1 a h)⟩
  else none

def earlier (src name : ByteArray) (role : Role) (force := false) :=
  match role with | .soname => Addition.setSoname? src name | .path => Addition.setPath? src name force

def named? (src name : ByteArray) (role : Role) (force := false) :=
  earlier src name role force <|> (if force then none else (choose? src name [] role).map Plan.output)

def set? (src name : ByteArray) (force := false) :=
  named? src name .path force <|> (alternatePath? src name force).map Subtype.val

theorem named_from {o : Removal.Original src true} {pool : Entry}
    (original : original? src name role = some (o,pool)) (member : idx < o.root.programs.size)
    (admitted : (candidate? o pool name [] idx inFile role).isSome) (priorMiss : earlier src name role = none) :
    ∃ p : Plan src name role, named? src name role = some p.output ∧ p.permitted ∧ p.Published := by
  have selected : (findAt? o pool name [] inFile role).isSome :=
    List.findSome?_isSome_iff.mpr ⟨idx,List.mem_range.mpr member,admitted⟩
  have found : (attempts o pool name [] role).isSome := by
    cases h : findAt? o pool name [] false role with
    | some r => simp [attempts,h]
    | none => cases inFile <;> simp_all [attempts]
  obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp found
  exact ⟨r.val, by simp [named?,priorMiss,choose?,original,hr], r.property⟩

theorem set_from {o : Removal.Original src true} {pool : Entry}
    (original : original? src name = some (o,pool)) (member : idx < o.root.programs.size)
    (admitted : (candidate? o pool name [] idx inFile).isSome) (priorMiss : Addition.setPath? src name false = none) :
    ∃ p : Plan src name, set? src name false = some p.output ∧ p.permitted ∧ p.Published := by
  obtain ⟨p,chosen,licensed⟩ := named_from original member admitted priorMiss
  exact ⟨p,by simp [set?,chosen],licensed⟩

theorem prior (ok : Addition.setPath? src name force = some b) :
    set? src name force = some b := by simp [set?,named?,earlier,ok]

end ElfTheory.FirstPath
