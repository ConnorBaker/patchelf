import ElfTheory.FirstPath

namespace ElfPairExtent
open ElfTheory Editor Editor.Header

structure Source (src : ByteArray) where
  original : Removal.Original src true
  pool : Entry
  interpSection : Entry
  ordinal : Nat
  program : Entry
  tail : Entry
  term : Nat
  held : List Area
  mappedNotes : List (List Bool)

private def shapes (notes : ResolutionNote.Carriers Area) := notes.2.map (·.2.map Option.isSome)

/-- Elect each original source on the file, including any object and linker demand on the
    old program size words. A combined setter leaves the memory-size word untouched. -/
def acquire (src path interp : ByteArray) : Option (Source src) := do
  let (o,pool) ← FirstPath.original? src path
  let g := o.root
  let f := g.f
  guard (!interp.isEmpty && !interp.data.contains 0 && interp.size+1 ≤ 4096)
  let interpSection := (← (Section.site src ".interp".toUTF8).toOption).entry
  let ordinal ← g.sections.findIdx? (·.base == interpSection.base)
  let [ph] := g.programs.toList.filter (·.kind == 3) | none
  let tail ← FirstPath.terminal g.sections pool
  let (0,term) ← (Dynamic.Named.cellAt f (g.named.file.bytes src) o.rows.length).toOption | none
  guard (interpSection.file == ph.file && interpSection.va == ph.va && tail.va == 0 && tail.base != interpSection.base &&
    tail.file.stop ≤ src.size && tail.kind != 0 && tail.kind != 8 &&
    o.rows.length < g.named.file.len / (2*f.width))
  let held ← FirstPathO32.protect? src g o.rows g.programs
    [⟨ph.base+f.rowSize true,f.width⟩,⟨ph.base+f.memorySize,f.width⟩,⟨f.pick 28 32,f.width⟩]
  let notes ← ((ResolutionNote.carriers src.size pure).run.run src).toOption
  let carried := notes.1 ++ notes.2.flatMap fun (p,worlds) => p :: worlds.reduceOption
  return ⟨o,pool,interpSection,ordinal,ph,tail,term,(held++carried).eraseDups,shapes notes⟩

structure Extent where
  nominal : Nat
  added : Nat
deriving Repr

/-- A positive prefix of the surviving table may end the nominal pathname window.
    In descending length order its first fitting prefix minimizes new zero padding. -/
def prefixes (tail : ByteArray) (wire : Nat) :=
  (List.range (min tail.size (4096-wire))).reverse.filterMap fun i =>
    if tail[i]? == some 0 then some (i+1) else none

def forWidth (available : List Nat) (wire n : Nat) : Extent :=
  let slack := n-wire
  ⟨n,slack-(available.find? (· ≤ slack)).getD 0⟩

def choices (src : ByteArray) (s : Source src) (wire : Nat) (fixed := true) : List Extent :=
  let f := s.original.root.f
  let available := prefixes (s.tail.file.bytes src) wire
  ((List.range' wire (4097-wire)).filterMap fun n =>
    if !fixed || preserves src s.held [f.putWord s.program.base (f.rowSize true) n] then some (forWidth available wire n)
    else none).mergeSort (fun a b => a.added < b.added || (a.added == b.added && a.nominal ≤ b.nominal))

/-- Each surviving zero ending the nominal field gives a different writable layout.
    The final alternative puts the last byte in padding before the retained table. -/
def fillings (tail : ByteArray) (wire n : Nat) :=
  let slack := n-wire
  ((prefixes tail wire).filterMap fun k => if k ≤ slack then some (slack-k) else none) ++ [slack]

/-- The expanded directory and rows are determined before asking which original
    meanings observe any of the resulting byte assignments. -/
structure Proposal (path interp : ByteArray) where
  metadata : Writes
  atRows : Nat
  rows : ByteArray
  before : ByteArray
  oldPool : ByteArray
  afterInterp : ByteArray
  programs : Array Entry
  after : List Removal.Row

abbrev Proposal.pool (p : Proposal path interp) := p.oldPool ++ path.push 0
def Proposal.suffix (p : Proposal path interp) := p.before ++ (p.pool ++ (interp.push 0 ++ p.afterInterp))

def Proposal.writes (p : Proposal path interp) (src : ByteArray) :=
  p.metadata ++ [(src.size,p.suffix),(p.atRows,p.rows)]

def Proposal.areas (p : Proposal path interp) (src : ByteArray) :=
  (p.writes src).map fun (pos,b) => Area.mk pos b.size

structure Built (src path interp : ByteArray) where
  plan : Proposal path interp
  held : List Area
  bounds : held.all (·.stop ≤ src.size)
  allowed : preserves src held (plan.writes src)
  room : plan.atRows+plan.rows.size ≤ src.size
  metadata : ∀ w ∈ plan.metadata, w.1+w.2.size ≤ src.size

abbrev Built.writes {src : ByteArray} (b : Built src path interp) := b.plan.writes src

theorem Built.keeps {src : ByteArray} (b : Built src path interp) {a : Area} (member : a ∈ b.held) :
    a.bytes (emit src b.writes) = a.bytes src :=
  OldStorage.emit_keeps _ _ _ _ b.allowed member (of_decide_eq_true <| List.all_eq_true.mp b.bounds a member)

private def coords (f : Format) (s : Entry) (program : Bool) (pos va size : Nat) : Writes :=
  [f.putWord s.base (f.rowOffset program) pos,f.putWord s.base (f.rowAddress program) va,
   f.putWord s.base (f.rowSize program) size]

/-- A relocated source directory must describe the real PT_PHDR and leave at least
    one byte of e_phoff available. The original complete table is inside EOF. -/
def directory? (src : ByteArray) (s : Source src) : Option (Area × Entry) := do
  let spec ← (tableSpec src true).toOption
  let dir : Area := ⟨spec.pos,spec.stride*spec.count⟩
  let [phdr] := s.original.root.programs.toList.filter (·.kind == 6) | none
  let f := s.original.root.f
  guard (phdr.file == dir && phdr.extent == dir.len && dir.stop ≤ src.size &&
    !(List.range f.width).all (fun i => s.held.any (·.covers ⟨f.pick 28 32+i,1⟩)))
  return (dir,phdr)

private def commonSize (s : Source src) (path interp : ByteArray) (dir : Option (Area × Entry)) :=
  dir.elim 0 (·.1.len) + (s.pool.file.bytes src ++ path.push 0).size + (interp.push 0).size

private def location (src path interp : ByteArray) (s : Source src) (dir : Option (Area × Entry)) (idx : Nat) :
    Option (Σ start, ExtendedLoad.Offer src s.original.root.programs idx start (commonSize s path interp dir)) := do
  let alignment := if dir.isSome then max s.original.root.f.width s.pool.alignment else s.pool.alignment
  let start ← ExtendedLoad.start? src s.original.root.programs idx alignment (commonSize s path interp dir)
  return ⟨start,← ExtendedLoad.offer? src s.original.root.programs idx start (commonSize s path interp dir)⟩

/-- The projected LOAD rows determine which original NOTE may acquire a mapped
    interval in each world. Original NOTE declarations keep their order. -/
private def sameNoteWorlds (s : Source src) (view : ByteArray) (size : Nat) :=
  (((ResolutionNote.carriers size pure).run.run view).toOption.map shapes) == some s.mappedNotes

def locations (src path interp : ByteArray) (s : Source src) (dir : Option (Area × Entry)) :=
  (List.range s.original.root.programs.size).filter fun i => (location src path interp s dir i).any fun ⟨start,loc⟩ =>
    sameNoteWorlds s (emit src loc.writes) (start + commonSize s path interp dir + s.tail.file.len)

/-- Re-elect placement and all affected original readers for the combined choice. -/
def offer (src path interp : ByteArray) (s : Source src) (choice : Extent) (directory : Option (Area × Entry)) (idx pad : Nat) : Option (Proposal path interp) := do
  let o := s.original
  let g := o.root
  let f := g.f
  let raw := interp.push 0
  let oldPool := s.pool.file.bytes src
  let pool := oldPool ++ path.push 0
  let tail := s.tail.file.bytes src
  let dirSize := directory.elim 0 (·.1.len)
  let nominal := pool.size + choice.nominal
  let ⟨start,loc⟩ ← location src path interp s directory idx
  let pos := start+dirSize
  let va := loc.va+dirSize
  let first := pos+pool.size+raw.size
  let added := if pad == choice.nominal-raw.size then firstFree [] (first+pad) s.tail.alignment 0 - first else pad
  let budget := 2*g.pages.foldl max 0
  guard (start-src.size ≤ budget && added ≤ choice.nominal+budget && first+added+tail.size ≤ f.limit)
  let afterInterp := ByteArray.mk (Array.replicate added 0) ++ tail
  let payload := pool ++ (raw ++ afterInterp)
  guard (raw.size ≤ choice.nominal && choice.nominal ≤ 4096 && nominal ≤ payload.size && payload[nominal-1]? == some 0)
  let tailPos := first+added
  guard (tailPos % max 1 s.tail.alignment == 0 &&
    sameNoteWorlds s (emit src loc.writes) (tailPos+tail.size))
  let physical ← (f.read src (loc.old.base+f.physical) f.width).toOption
  let interpPA := physical+(va+pool.size-loc.old.va)
  guard (interpPA < f.limit)
  let changed := loc.writes ++ coords f s.program true (pos+pool.size) (va+pool.size) choice.nominal ++
    [f.putWord s.program.base f.physical interpPA]
  let (programWrites,dirBytes) ← match directory with
    | none => pure (changed,ByteArray.empty)
    | some (table,phdr) => do
      let pa := physical+(loc.va-loc.old.va)
      let bind := [f.putWord 0 (f.pick 28 32) start]
      guard (pa < f.limit && loc.va % f.width == 0 && pos % max 1 s.pool.alignment == 0 && preserves src s.held bind)
      let self := coords f phdr true start loc.va table.len ++
        [f.putWord phdr.base f.memorySize table.len,f.putWord phdr.base f.physical pa]
      pure (bind,table.bytes (emit src (changed ++ self)))
  let syms ← (Dynamic.sectionSymbolFields src g.sections s.pool g.named.info va pool.size).toOption
  let iSyms ← (Dynamic.sectionSymbolFields src g.sections s.interpSection s.ordinal (va+pool.size) raw.size [] (some raw)).toOption
  let rows := FirstPathSource.active o.rows va pool.size s.pool.file.len ++ [(0,s.term)]
  let metadata := programWrites ++ coords f s.pool false pos va pool.size ++ syms ++
    [f.putWord s.tail.base (f.rowOffset false) tailPos] ++ coords f s.interpSection false (pos+pool.size) (va+pool.size) raw.size ++ iSyms
  let rawRows := DynamicRows.write f (g.named.file.bytes src) rows
  return ⟨metadata,g.named.file.pos,rawRows,ByteArray.mk (Array.replicate (start-src.size) 0) ++ dirBytes,oldPool,afterInterp,loc.programs,rows⟩

def Proposal.permitted (p : Proposal path interp) (src : ByteArray) (held rowHeld : List Area) :=
  preserves src rowHeld [(p.atRows,p.rows)] ∧ (p.areas src).Pairwise (fun a b => !a.overlaps b) ∧
  held.all (·.stop ≤ src.size) ∧ preserves src held (p.writes src) ∧ p.atRows+p.rows.size ≤ src.size ∧
  p.metadata.all (fun w => w.1+w.2.size ≤ src.size)

instance (p : Proposal path interp) (src : ByteArray) (held rowHeld : List Area) : Decidable (p.permitted src held rowHeld) := by
  unfold Proposal.permitted
  infer_instance

def qualify (src : ByteArray) (s : Source src) (p : Proposal path interp) : Option (Built src path interp) := do
  let o := s.original
  let enrolled ← FirstPathO32.protect? src o.root o.rows p.programs (p.areas src)
  let held := (s.held ++ enrolled).eraseDups
  let rowHeld ← Removal.licensesStartup? src o.root o.rows p.after held (processorTag := Dynamic.Linkage.o32Tag)
  if h : p.permitted src held rowHeld then
    return ⟨p,held,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,fun _ w => of_decide_eq_true <| List.all_eq_true.mp h.2.2.2.2.2 _ w⟩
  none

def place (src path interp : ByteArray) (s : Source src) (c : Extent) (dir : Option (Area × Entry)) (idx : Nat) :=
  (fillings (s.tail.file.bytes src) (interp.size+1) c.nominal).findSome? fun pad =>
    (offer src path interp s c dir idx pad).bind (qualify src s)

def directories (src : ByteArray) (s : Source src) := none :: (directory? src s).toList.map some

def proposals (src path interp : ByteArray) (s : Source src) : Option (Built src path interp) :=
  (directories src s).findSome? fun dir =>
    (locations src path interp s dir).findSome? fun idx =>
      (choices src s (interp.size+1) dir.isNone).findSome? fun c => place src path interp s c dir idx

def build? (src path interp : ByteArray) : Option (Built src path interp) := do
  proposals src path interp (← acquire src path interp)

def edit? (src path interp : ByteArray) := (build? src path interp).map (fun b => emit src b.writes)

end ElfPairExtent
