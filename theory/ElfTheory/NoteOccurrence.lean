import Editor.ResolutionView

namespace OccurrenceErase
open Editor.Header Editor.ResolutionNote

/-- An absent hit leaves the payload alone. An incomplete frame, a different
    descriptor or competing hits do not determine this single-record edit. -/
def frame? (f : Format) (bytes : ByteArray) (alignment : Nat) (desc : ByteArray)
    (namedHead := false) : Option (Option Area) := do
  match (scanWith f bytes alignment (fun r d => (r,d.bytes bytes)) namedHead).1 with
  | [] => return none
  | [(r,d)] =>
    guard (d == desc && r.stop ≤ bytes.size)
    return some r
  | _ => none

def subtractFrame (b : ByteArray) (a : Area) := b.extract 0 a.pos ++ b.extract a.stop b.size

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
def readSegment (src : ByteArray) (ps : Array Entry) (p : Entry) (worlds : List (Option Area))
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
  let ⟨some (some desc),active⟩ ← (elected src).toOption | none
  guard (active.all (· == desc))
  let ((pt,ps),(st,ss)) ← (readDirectory src).toOption
  let (named,sections) ← sectionRecords? src ss desc
  let (_,sites) ← ((carriers src.size pure).run.run src).toOption
  let programs := ps.toList.filter (·.kind == 4)
  guard (programs.length == sites.length)
  let pieces ← (programs.zip sites).mapM fun (p,file,worlds) => do
    guard (p.file == file)
    readSegment src ps p worlds desc
  return ⟨(pt,ps),(st,ss),named,sections,pieces⟩

def interpret (src : ByteArray) : Option Meaning := (observe? src).map Bindings.meaning

def remaining (src : ByteArray) := (interpret src).map residual

end OccurrenceErase
