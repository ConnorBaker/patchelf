import NoteProjection

namespace OccurrenceErase
open Editor.Header Editor.ResolutionNote

/-- An absent hit leaves the payload alone. An incomplete frame, a different
    descriptor or competing hits do not determine this single-record edit. -/
def frame? (f : Format) (bytes : ByteArray) (alignment : Nat) (desc : ByteArray)
    (namedHead := false) : Option (Option Area) := do
  match (NoteProjection.scanWith f bytes alignment (fun r d => (r,d.bytes bytes)) namedHead).1 with
  | [] => return none
  | [(r,d)] =>
    guard (d == desc && r.stop ≤ bytes.size)
    return some r
  | _ => none

private def subtractFrame (b : ByteArray) (a : Area) := b.extract 0 a.pos ++ b.extract a.stop b.size

def remove (f : Format) (bytes : ByteArray) (alignment : Nat) (desc : ByteArray)
    (namedHead := false) : Option (Option ByteArray) := do
  return (← frame? f bytes alignment desc namedHead).map (subtractFrame bytes)

/-- Every accepted frame has the exact descriptor selected by the ordinary reader. -/
theorem selected {f bytes alignment desc named r}
    (h : frame? f bytes alignment desc named = some (some r)) :
    (scan f bytes alignment named).1 = [desc] ∧ r.stop ≤ bytes.size := by
  let hits := NoteProjection.scanWith f bytes alignment (fun a d => (a,d.bytes bytes)) named
  have projection := congrArg Prod.fst (NoteProjection.scan_map f bytes alignment
    (fun a d => (a,d.bytes bytes)) Prod.snd named)
  change hits.1.map Prod.snd = _ at projection
  rw [NoteProjection.scan_eq,← projection]
  unfold frame? at h
  change (match hits.1 with | [] => _ | [(_, _)] => _ | _ => _) = _ at h
  split at h <;> simp_all [guard,bind,Option.bind]
  split at h <;> simp_all

/-- Only the elected aligned record is subtracted, including nonzero padding.
    The bytes preceding and following it are retained in their original order. -/
theorem remove_at {f bytes alignment desc named r}
    (h : frame? f bytes alignment desc named = some (some r)) :
    remove f bytes alignment desc named =
      some (some (bytes.extract 0 r.pos ++ bytes.extract r.stop bytes.size)) := by
  simp [remove,subtractFrame,h]

/-- One opaque observation and the reader's elected interval within it. -/
structure Record where
  bytes : ByteArray
  frame : Option Area := none
  deriving BEq

/-- The same byte contents under one format, alignment and requested descriptor
    have the same election regardless of their file or virtual address. -/
def Record.read (f : Format) (alignment : Nat) (desc b : ByteArray) : Option Record :=
  (frame? f b alignment desc).map (Record.mk b)

abbrev Meaning := Carriers Record

def Record.foreign (r : Record) : ByteArray := r.frame.elim r.bytes (subtractFrame r.bytes)

/-- Displacement that exposes the contiguous suffix of a leading election. -/
def Record.leadingWidth (r : Record) := r.frame.elim 0 fun a => if a.pos = 0 then a.len else 0

def Record.consumed (r : Record) := r.frame.any fun a => a.pos == 0 && a.stop == r.bytes.size

def omitCarrier (record : Record) (pages : List (Option Record)) :=
  record.consumed && pages.all (·.all Record.consumed)

/-- Retain the original order and originally empty carriers. Omit a touched
    carrier only if every enrolled component is consumed in full. -/
def residual (m : Meaning) : NoteState :=
  let sections := m.1.filterMap fun r => if r.consumed then none else some r.foreign
  let segments := m.2.filterMap fun (r,worlds) =>
    if omitCarrier r worlds then none
    else some (r.foreign,worlds.map (Option.map Record.foreign))
  (some ⟨none,[]⟩,some (sections,segments))

/-- Retain the row and each page's original backing with the reading it supplied. -/
private def segment (src : ByteArray) (ps : Array Entry) (p : Entry) (worlds : List (Option Area))
    (desc : ByteArray) : Option (Entry × Record × List (Option (Area × Record))) := do
  let read (a : Area) := Record.read (format src) p.alignment desc (a.bytes src)
  let nominal ← read p.file
  if p.extent == 0 || !covered ps p || (p.alignment ≥ 4 && p.alignment &&& (p.alignment-1) != 0) then
    return (p,nominal,worlds.map (Option.map fun a => (a,⟨a.bytes src,none⟩)))
  return (p,nominal,← worlds.mapM (·.mapM (fun a => (a,·) <$> read a)))

structure Bindings where
  programTable : Area × Array Entry
  sectionTable : Area × Array Entry
  named : Entry
  sections : List (Entry × Record)
  programs : List (Entry × Record × List (Option (Area × Record)))

def Bindings.meaning (b : Bindings) : Meaning :=
  (b.sections.map Prod.snd,b.programs.map fun (_,r,worlds) => (r,worlds.map (Option.map Prod.snd)))

def sectionRecords? (src : ByteArray) (ss : Array Entry) (desc : ByteArray) :
    Option (Entry × List (Entry × Record)) := do
  let scope ← (Editor.Section.inSections src ss).toOption
  let named ← (scope.lookup sectionName).toOption
  guard (named.kind == 7)
  let names ← (ss.toList.drop 1).mapM (fun s => (Editor.StringPool.lookup scope.2 s.nameIndex).toOption)
  guard (names.count sectionName == 1)
  let namedBytes := named.file.bytes src
  let some head ← frame? (format src) namedBytes 4 desc true | none
  -- The named reader accepts a foreign head too. Require an actual cache
  -- record at that elected position before removing anything from this section.
  guard ((← frame? (format src) namedBytes 4 desc) == some head)
  let sections := (ss.toList.filter (·.kind == 7)).map fun s =>
    (s,Record.mk (s.file.bytes src) (if s.base == named.base then some head else none))
  return (named,sections)

/-- Interpret original roots before dropping their absolute coordinates.
    A surviving named tail needs a fresh section identity without the cache name. -/
def observe? (src : ByteArray) : Option Bindings := do
  let ⟨some (some desc),[active]⟩ ← (inspect src).toOption | none
  guard (desc == active)
  let ((pt,ps),(st,ss)) ← (readDirectory src).toOption
  let (named,sections) ← sectionRecords? src ss desc
  let (_,sites) ← ((carriers src.size pure).run.run src).toOption
  let programs := ps.toList.filter (·.kind == 4)
  guard (programs.length == sites.length)
  let pieces ← (programs.zip sites).mapM fun (p,file,worlds) => do
    guard (p.file == file)
    segment src ps p worlds desc
  return ⟨(pt,ps),(st,ss),named,sections,pieces⟩

def interpret (src : ByteArray) : Option Meaning := (observe? src).map Bindings.meaning

def remaining (src : ByteArray) := (interpret src).map residual

theorem congruent {a b : ByteArray} (h : interpret a = interpret b) :
    remaining a = remaining b := congrArg (Option.map residual) h

-- A complete cache packet inside a foreign descriptor is retained, including
-- when a genuine cache packet precedes or follows that foreign record.
example (f : Format) :
    let desc : ByteArray := ⟨#[65,0,0]⟩
    let c := (encode f desc).set! 23 90
    let foreign := f.encode 0 4 ++ f.encode c.size 4 ++ f.encode 0 4 ++ c
    remove f c 4 desc = some (some ByteArray.empty) ∧
    remove f foreign 4 desc = some none ∧
    remove f (c ++ foreign) 4 desc = some (some foreign) ∧
    remove f (foreign ++ c) 4 desc = some (some foreign) ∧
    remove f (c.extract 0 23) 4 desc = none ∧ remove f (c ++ c) 4 desc = none := by
  obtain ⟨word,order⟩ := f
  cases word <;> cases order <;> decide +kernel

/-- Package control for the independent section-name and record elections. -/
def namedRoots (src : ByteArray) : Option Bool := do
  let ((_,_),(_,ss)) ← (readDirectory src).toOption
  let s ← (Editor.Section.namedEntry src sectionName).toOption
  let some other := ss.find? fun e => e.kind == 7 && e.base != s.base | none
  let f := format src
  let packet := s.file.bytes src
  let foreign := packet.set! (f.lowByte 4 + 8) 0
  let appendNamed := fun b => emit (src ++ b) [f.putWord s.base (f.rowOffset false) src.size,
    f.putWord s.base (f.rowSize false) b.size]
  let withTail := appendNamed (packet ++ foreign)
  let withForeignHead := appendNamed (foreign ++ packet)
  let tailOnly := appendNamed foreign
  let detached := emit tailOnly [(s.base,f.encode 0 4)]
  let twice := emit src [(other.base,f.encode s.nameIndex 4)]
  let some ⟨_,some (sections,_)⟩ := remaining withTail | none
  return sections == ((ss.toList.filter (·.kind == 7)).map fun n =>
      if n.base == s.base then foreign else n.file.bytes src) &&
    (inspect withForeignHead).toOption == (inspect src).toOption && (remaining withForeignHead).isNone &&
    (inspect tailOnly).toOption == (inspect src).toOption &&
    (← (inspect detached).toOption).named.isNone && (remaining twice).isNone

/-- Byte count of the two retained slices without copying their contents. -/
def Record.width (r : Record) := r.frame.elim r.bytes.size fun a =>
  min a.pos r.bytes.size + (r.bytes.size-a.stop)

@[simp] theorem Record.size_foreign (r : Record) : r.foreign.size = r.width := by
  obtain ⟨b, _ | a⟩ := r <;> simp [Record.foreign,Record.width,subtractFrame,ByteArray.size_extract] <;> omega

/-- Every present mapped reading has exactly the header width. The nominal
    file slice can be clipped at EOF and supplies a lower bound. -/
def width? (old lower : Nat) (pages : List Nat) : Option Nat :=
  let w := pages.head?.getD (max old lower)
  if (∀ k ∈ pages, k = w) ∧ lower ≤ w then some w else none

theorem width_iff {old lower : Nat} {pages : List Nat} :
    (width? old lower pages).isSome ↔ ∃ n, (∀ k ∈ pages, k = n) ∧ lower ≤ n := by
  cases pages with
  | nil => simp [width?,Nat.le_max_right]; exact ⟨lower,Nat.le_refl lower⟩
  | cons w ws => simp [width?,and_assoc]

theorem width_picked {old lower n : Nat} {pages : List Nat} (ok : width? old lower pages = some n) :
    lower ≤ n ∧ ∀ k ∈ pages, k = n := by
  simp only [width?] at ok
  split at ok <;> grind

@[simp] theorem width_unmapped (old lower : Nat) : width? old lower [] = some (max old lower) := by
  simp [width?,Nat.le_max_right]

def programWidth (old : Nat) (record : Record) (pages : List (Option Record)) : Option Nat :=
  width? old record.width (pages.reduceOption.map Record.width)

theorem programWidth_iff {old r pages} : (programWidth old r pages).isSome ↔
    ∃ n, (∀ page ∈ pages.reduceOption, page.foreign.size = n) ∧ r.foreign.size ≤ n := by
  simp [programWidth,width_iff]

/-- A second, runtime-inactive PT_NOTE names a copy of the cache in the file.
    The mapped descriptor is still provided by the original active PT_NOTE. -/
def nominalOnly (src : ByteArray) : Option Bool := do
  let ((_,ps),_) ← (readDirectory src).toOption
  let p ← ps.find? fun p => p.kind == 4 && p.file.len == 0 && p.extent == 0
  let s ← (Editor.Section.namedEntry src sectionName).toOption
  let f := format src
  let file := emit src [f.putWord p.base (f.rowOffset true) s.file.pos,
    f.putWord p.base (f.rowSize true) s.file.len]
  let m ← interpret file
  let (_,r,worlds) ← ((ps.toList.filter (·.kind == 4)).zip m.2).find? (·.1.base == p.base)
  return (inspect file).toOption == (inspect src).toOption && r.consumed && worlds.all Option.isNone

end OccurrenceErase
