import ElfTheory.Removal
import ElfTheory.LoadMapping
import Editor.ResolutionErase
import Editor.ResolutionSearch

namespace TailBuild
open Editor Editor.Header ResolutionNote ElfTheory

/-- Resolve all searched operands in original order. Every linked and mapped
    interpretation must agree with the names being cached for the application. -/
def inputs (o : Removal.Original src) : Option (List (Nat × ByteArray)) := do
  let tagged ← o.tables.mapM fun pool => (Dynamic.pathRows o.rows).mapM fun (tag,i) =>
    (fun name => (tag,name)) <$> (Dynamic.queryName pool i).toOption
  let first :: others := tagged | none
  guard (others.all (· == first))
  return first

/-- Source capacity for preserving the original NOTE prefix and appending a
    record of this size on the same set of readable file pages. -/
def offers (src : ByteArray) (ps ss : Array Entry) (pt st : Area) (recordSize : Nat) : Option (Entry × List Tail) := do
  let [prior] := ps.toList.filter (·.kind == 4) | none
  guard (prior.alignment == 4 && covered ps prior && prior.file.len == prior.extent)
  let raw := prior.file.bytes src
  guard ((scan (format src) raw 4).2 == prior.file.len && (← (mappedNotes src ps prior).toOption).all (· == raw))
  return (prior,ps.toList.filterMap fun load => readableTail? src ps ss [⟨0,64⟩,pt,st] prior load (raw.size+recordSize) false)

/-- Append a section without renumbering existing ones. The chosen PT_NOTE
    describes the old packet followed by the new record. -/
def registration (src record : ByteArray) (st : Area) (count : Nat) (labels prior : Entry) (t : Tail) : Writes := Id.run do
  let f := format src
  let raw := prior.file.bytes src
  let pos := t.pos + raw.size
  let spellings := labels.file.bytes src
  let extended := spellings ++ sectionName.push 0
  let tablePos := aligned (src.size+extended.size) f.width
  let table := emit (st.bytes src) [f.putWord (labels.base-st.pos) (f.rowOffset false) src.size,
    f.putWord (labels.base-st.pos) (f.rowSize false) extended.size]
  let zero := fun n => ByteArray.mk (Array.replicate n (0 : UInt8))
  let row := emit (zero (f.stride false)) [(0,f.encode spellings.size 4),(4,f.encode 7 4),
    f.putWord 0 8 2,f.putWord 0 (f.rowOffset false) pos,f.putWord 0 (f.rowAddress false) (t.va+raw.size),
    f.putWord 0 (f.rowSize false) record.size,f.putWord 0 (f.rowAlignment false) 4]
  let pg := f.putWord prior.base
  let len := raw.size+record.size
  return t.writes ++ [pg (f.rowOffset true) t.pos,pg (f.rowAddress true) t.va,
    pg f.physical t.va,pg (f.rowSize true) len,pg f.memorySize len,
    f.putWord 0 (f.pick 32 40) tablePos,(f.pick 48 60,f.encode (count+1) 2),
    (src.size,extended ++ zero (tablePos-src.size-extended.size) ++ table ++ row)]

/-- The packet fits before original EOF, is disjoint from all subsequent
    writes, and every enrolled original byte has a license. -/
def room (src body : ByteArray) (pos : Nat) (later : Writes) (held : List Area) :=
  decide (pos+body.size ≤ src.size) && later.all (fun (i,b) => pos+body.size ≤ i || i+b.size ≤ pos) &&
    held.all (·.stop ≤ src.size) && preserves src held ((pos,body)::later)

/-- Source storage and byte permissions suffice for the actual physical
    packet and retained ranges, independently of the two final lookups. -/
theorem from_room (ok : room src body pos later held) :
    let out := emit src ((pos,body)::later)
    (Area.mk pos body.size).bytes out = body ∧ ∀ a ∈ held, a.bytes out = a.bytes src := by
  obtain ⟨⟨⟨bound,apart⟩,oldBounds⟩,licensed⟩ :=
    (by simpa only [room,Bool.and_eq_true,decide_eq_true_eq] using ok : ((_ ∧ _) ∧ _) ∧ _)
  refine ⟨?_,fun a m => OldStorage.emit_keeps src _ held a licensed m (of_decide_eq_true (List.all_eq_true.mp oldBounds a m))⟩
  let a : Area := ⟨pos,body.size⟩
  let mid := body.copySlice 0 src pos body.size
  obtain ⟨pre,old,post,base,_,_,cut⟩ := splitWrite src body pos bound
  have installed : a.bytes mid = body := by
    change (body.copySlice 0 src pos body.size).extract pos (pos+body.size) = body
    rw [←cut,←base,ByteArray.extract_append,ByteArray.extract_append_eq_right rfl rfl]
    simp
  have frame : preserves mid [a] later := by
    apply List.all_eq_true.mpr
    intro w hw
    obtain ⟨i,b⟩ := w
    rcases (show pos+body.size ≤ i ∨ i+b.size ≤ pos by simpa using List.all_eq_true.mp apart (i,b) hw) with h|h <;>
      simp [a,Area.stop,Std.Rco.HasRcoIntersection.intersection] <;> omega
  apply (OldStorage.emit_keeps mid later [a] a frame (by simp) ?_).trans installed
  change pos+body.size ≤ mid.size
  simp [mid,ByteArray.copySlice_eq_append,ByteArray.size_extract]; omega

def requested (src desc : ByteArray) : Option NoteState := do
  let ⟨some ⟨none,[]⟩,some (ss,[(s,vs)])⟩ := state src | none
  let r := encode (format src) desc
  return ⟨some ⟨some (some desc),[desc]⟩,some (ss++[r],[(s++r,vs.map (·.map (·++r)))])⟩

/-- The producer exposes the same parseable NOTE records at both consumer
    roots. The opaque carriers include the original bytes between records. -/
def first (src desc : ByteArray) : Option { out : ByteArray // some (state out) = requested src desc } := do
  let o ← Removal.original? src
  let ⟨expected,source⟩ ← (requested src desc).attach
  let ((pt,ps),(st,ss)) ← (readDirectory src).toOption
  let labels ← (Section.stringTable src ss).toOption
  let f := format src
  guard (labels.va == 0 && (← (f.read src (labels.base+8) f.width).toOption) &&& 2 == 0 &&
    aligned (src.size + labels.file.len + sectionName.size + 1) f.width + st.len + f.stride false < f.limit &&
    ss.size+1 < 0xff00 && validDescriptor desc && desc.size < 2^32)
  let r := encode f desc
  let (prior,ts) ← offers src ps ss pt st r.size
  ts.findSome? fun t => do
    let body := prior.file.bytes src ++ r
    let later := registration src r st ss.size labels prior t
    let ws := (t.pos,body)::later
    let targets := ws.map fun (i,b) => Area.mk i b.size
    let held ← Removal.subscribers? src o.root o.rows targets
    let sections := (ss.toList.filter (·.kind != 8)).map (·.file)
    let segments := (ps.toList.filter fun p => ![1,6].contains p.kind).map (·.file)
    guard (room src body t.pos later (held++sections++segments))
    let out := emit src ws
    let (_,after) ← (Section.rows out true).toOption
    guard (LoadMapping.agrees ps after)
    if h : state out = expected then return ⟨out,(congrArg some h).trans source.symm⟩ else none

end TailBuild

def main (args : List String) : IO UInt32 := do
  let [file,destination] := args | return 2
  let src ← IO.FS.readBinFile file
  let some o := ElfTheory.Removal.original? src | throw (IO.userError "original roots")
  let some names := TailBuild.inputs o | throw (IO.userError "different resolution names")
  let desc ← IO.ofExcept (← Editor.ResolutionSearch.descriptor names)
  let ((pt,ps),(st,ss)) ← IO.ofExcept (Editor.Header.readDirectory src)
  let size := (Editor.ResolutionNote.encode (Editor.Header.format src) desc).size
  let some (_,tails) := TailBuild.offers src ps ss pt st size | throw (IO.userError "no common complete NOTE")
  IO.println s!"descriptor={desc.size} candidate tails={tails.map (·.pos)}"
  let some ⟨out,_⟩ := TailBuild.first src desc | throw (IO.userError "no licensed cache assignment")
  IO.FS.writeBinFile destination out
  return 0
