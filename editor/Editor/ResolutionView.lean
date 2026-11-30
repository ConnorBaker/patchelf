import Editor.Section
import Editor.AreaQuery

namespace Editor.ResolutionNote

open Header (Area Entry Format)
open Acquisition
abbrev E := Except String
def sectionName := ".note.nixos.ldcache".toUTF8
def owner := "NixOS\x00".toUTF8
def noteType := 0x63a86cb6
def aligned (n a : Nat) := (n+a-1)/a*a

/-- Interpret each selected record using its relative aligned frame and its descriptor.
    The cursor may pass EOF in the trailing padding of the final frame. -/
def scanWith (f : Format) (bytes : ByteArray) (alignment : Nat)
    (project : Area → Area → α) (namedHead := false) : List α × Nat := Id.run do
  let mut i := 0
  let mut records := []
  let a := max 4 alignment
  if a &&& (a-1) != 0 then return ([],0)
  for _ in [:bytes.size/12] do
    if i+12 > bytes.size then break
    let n := (f.read bytes i 4).toOption.getD 0
    let d := (f.read bytes (i+4) 4).toOption.getD 0
    let start := i+aligned (12+n) a
    if start+d > bytes.size then break
    let width := aligned (start-i+d) a
    if namedHead || ((f.read bytes (i+8) 4).toOption == some noteType && bytes.extract (i+12) (i+12+n) == owner) then
      records := project ⟨i,width⟩ ⟨start,d⟩ :: records
    i := i+width
    if namedHead then break
  return (records.reverse,i)

/-- Framed cache descriptors and the cursor after the last consumed record. -/
def scan (f : Format) (bytes : ByteArray) (alignment : Nat) (namedHead := false) : List ByteArray × Nat :=
  scanWith f bytes alignment (fun _ d => d.bytes bytes) namedHead

structure Views where
  named : Option (Option ByteArray)
  runtime : List ByteArray
  deriving BEq, DecidableEq

def covered (ps : Array Entry) (p : Entry) : Bool :=
  ps.any fun l => l.kind == 1 && (Area.mk l.va l.extent).covers ⟨p.va,p.extent⟩

def validDescriptor (b : ByteArray) := b.size ≥ 2 && b.extract (b.size-2) b.size == ByteArray.mk #[0,0]

open Header (View tableSpec table check format)

private def originAt (size : Nat) (ps : Array Entry) (p : Entry) (page : Nat) : Option Area := do
  guard (Header.compatible ps page)
  let pos ← ps.findSome? fun l =>
    let off := p.va+l.file.pos-l.va
    if l.kind == 1 && p.va+l.file.pos ≥ l.va && off+p.extent ≤ size &&
        Header.filePagesWith ps page (fun fl => fl &&& 4 != 0) off p.va p.extent then some off else none
  return ⟨pos,p.extent⟩

def noteOrigins (size : Nat) (ps : Array Entry) (p : Entry) : E (List Area) := do
  let worlds := Header.pageSizes.filter (Header.compatible ps)
  if worlds.isEmpty then throw "no compatible note page size"
  worlds.mapM fun page => do
    let some a := originAt size ps p page | throw "unmapped runtime note"
    return a

def mappedNotes (src : ByteArray) (ps : Array Entry) (p : Entry) : E (List ByteArray) :=
  return (← noteOrigins src.size ps p).map (·.bytes src)

private def noteEntries (head : ByteArray) (size : Nat) (pg : Bool) : Reading (Array Entry) := do
  let t ← liftExcept (tableSpec head pg)
  let raw ← fetch ⟨t.pos,t.stride*t.count⟩
  let tableView : View := ⟨size,fun i j => raw.extract (i-t.pos) (j-t.pos)⟩
  return (← liftExcept (table tableView head pg)).2

abbrev Carriers (α : Type) := List α × List (α × List (Option α))

/-- Observe each section and segment carrier in directory order. A page world
    can select a different backing, or have none. Enrolling the complete opaque
    payload includes the bytes between records. -/
def carriers (size : Nat) (read : Area → Reading α) : Reading (Carriers α) := do
  let head ← fetch ⟨0,64⟩
  let ss ← noteEntries head size false
  let ps ← noteEntries head size true
  let sections ← (ss.toList.filter (·.kind == 7)).mapM fun s => read s.file
  let segments ← (ps.toList.filter (·.kind == 4)).mapM fun p => do
    let mapped ← Header.pageSizes.mapM fun q => (originAt size ps p q).mapM read
    return (← read p.file,mapped)
  return (sections,segments)

def carrierAreas (size : Nat) : Reading (List Area) := do
  let (ss,ps) ← carriers size pure
  return ss ++ ps.flatMap fun (p,worlds) => p :: worlds.reduceOption

/-- The ELF directory selects which bounded pool interprets section names. -/
def sectionDirectory (size : Nat) : Reading (ByteArray × Array Entry × Area) := do
  let head ← fetch ⟨0,64⟩
  liftExcept (check head)
  let ss ← noteEntries head size false
  return (head,ss,(← liftExcept (Section.stringTable head ss)).file)

def selectedViews (size : Nat) (head : ByteArray) (election : E (Option Entry)) (validate := true) : Reading Views := do
  let f := format head
  let named ← (← liftExcept election).mapM fun s => do
    return (scan f (← fetch s.file) 4 true).1.head?
  let ps ← noteEntries head size true
  let mut runtime := []
  for p in ps do
    if p.kind != 4 || p.extent == 0 || !covered ps p ||
      (p.alignment ≥ 4 && p.alignment &&& (p.alignment-1) != 0) then continue
    let data ← (← liftExcept (noteOrigins size ps p)).mapM fetch
    let readings := data.map fun b => (scan f b p.alignment).1
    let some first := readings.head? | throw "no compatible note page size"
    unless readings.all (· == first) do throw "ambiguous mapped resolution note"
    runtime := runtime ++ first
  if validate && runtime.head?.any (!validDescriptor ·) then throw "a resolution cache note is already present with an invalid descriptor"
  return ⟨named,runtime⟩

/-- Trace the actual section, segment and page-selected NOTE observations. -/
def reading (size : Nat) (validate := true) : Reading Views := do
  let (head,ss,labels) ← sectionDirectory size
  let scope : Section.Scope := (ss,← fetch labels)
  selectedViews size head (scope.lookup? sectionName) validate

def inspect (src : ByteArray) : E Views := (reading src.size).run.run src

/-- Erasure elects framed records even when the resolver rejects their descriptor. -/
def elected (src : ByteArray) : E Views := (reading src.size false).run.run src

private theorem same_bind_success {q : Except String α} {f g : α → Except String β}
    (law : ∀ a x, f a = .ok x → g a = .ok x) :
    ∀ x, (q >>= f) = .ok x → (q >>= g) = .ok x := by
  cases q with | error e => simp [bind,Except.bind] | ok a => exact law a
/-- A successful resolution view was already a successful structural election. -/
theorem elected_of_inspect (h : inspect src = .ok v) : elected src = .ok v := by
  revert v
  simp only [inspect,elected,reading,selectedViews,reading_bind]
  repeat' (apply same_bind_success; intro a)
  simp only [Bool.true_and,Bool.false_and,Bool.false_eq_true,ite_false]
  split
  · intro x h; cases h
  · exact fun _ h => h

abbrev NoteState := Option Views × Option (Carriers ByteArray)

/-- Preserve the selected records and each original opaque carrier's payload. -/
def noteState (size : Nat) : Query NoteState := do
  return ((← (reading size).run).toOption,(← (carriers size fetch).run).toOption)

def state (src : View) := (noteState src.size).run src

@[simp] theorem state_fst (src : ByteArray) : (state src).1 = (inspect src).toOption := by
  simp only [state,noteState,inspect,bind,Query.run_bind]
  rfl

/-- Only the ELF readers establish note presence. A literal match alone is inconclusive. -/
def marked (b : ByteArray) : Bool := Id.run do
  for i in [:b.size] do
    if (b[i]! == 78 && b.extract i (i+6) == owner) ||
       (b[i]! == 46 && b.extract i (i+sectionName.size+1) == sectionName.push 0) then
      return (inspect b).toOption.all fun v => v.named.isSome || !v.runtime.isEmpty
  return false

end Editor.ResolutionNote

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

/-- Original intervals left opaque by each independently elected occurrence. -/
def Bindings.foreignAreas (b : Bindings) : List Area := Id.run do
  let keep := fun (a : Area) (r : Record) => match r.frame with
    | none => [a]
    | some f => ([⟨a.pos,f.pos⟩,⟨a.pos+f.stop,a.len-f.stop⟩] : List Area).filter (·.len != 0)
  return b.sections.flatMap (fun (s,r) => keep s.file r) ++ b.programs.flatMap fun (p,r,worlds) =>
    keep p.file r ++ worlds.reduceOption.flatMap (fun (a,s) => keep a s)

def remaining (src : ByteArray) := (interpret src).map residual

end OccurrenceErase
