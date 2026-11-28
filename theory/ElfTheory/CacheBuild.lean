import ElfTheory.Removal
import ElfTheory.LoadMapping
import Editor.ResolutionErase
import Editor.ResolutionRegister

namespace ElfTheory.CacheBuild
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
def offers (src : ByteArray) (ps ss : Array Entry) (pt st : Area) (prior : Entry) (recordSize : Nat) : Option (List Tail) := do
  guard (prior.alignment == 4 && covered ps prior && prior.file.len == prior.extent)
  let raw := prior.file.bytes src
  guard ((scan (format src) raw 4).2 == prior.file.len && (← (mappedNotes src ps prior).toOption).all (· == raw))
  return ps.toList.filterMap fun load => readableTail? src ps ss [⟨0,64⟩,pt,st] prior load (raw.size+recordSize) false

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

def requested (original : NoteState) (desc record : ByteArray) (index : Nat) : Option NoteState := do
  let ⟨some ⟨none,[]⟩,some (ss,ps)⟩ := original | none
  let (bytes,worlds) ← ps[index]?
  return ⟨some ⟨some (some desc),[desc]⟩,
    some (ss++[record],ps.set index (bytes++record,worlds.map (·.map (·++record))))⟩

/-- The producer exposes the same parseable NOTE records at both consumer
    roots. The opaque carriers include the original bytes between records. -/
def first (src desc : ByteArray) : Option { out : ByteArray // ∃ i, some (state out) = requested (state src) desc (encode (format src) desc) i } := do
  let o ← Removal.original? src
  let _ ← inputs o
  let ((pt,ps),(st,ss)) ← (readDirectory src).toOption
  let labels ← (Section.stringTable src ss).toOption
  let f := format src
  guard (labels.va == 0 && (← (f.read src (labels.base+8) f.width).toOption) &&& 2 == 0 &&
    ss.size+1 < 0xff00 && validDescriptor desc && desc.size < 2^32)
  let r := encode f desc
  let original := state src
  (ps.toList.filter (·.kind == 4)).zipIdx.findSome? fun (prior,index) => do
    let ⟨expected,source⟩ ← (requested original desc r index).attach
    let ts ← offers src ps ss pt st prior r.size
    ts.findSome? fun t => do
      let body := prior.file.bytes src ++ r
      let directory ← (registration src src.size st ss.size labels prior none t.pos t.va prior.file.len r.size).toOption
      let later := t.writes ++ directory
      let ws := (t.pos,body)::later
      let targets := ws.map fun (i,b) => Area.mk i b.size
      let held ← Removal.subscribers? src o.root o.rows targets
      let sections := (ss.toList.filter (·.kind != 8)).map (·.file)
      let segments := (ps.toList.filter fun p => ![1,6].contains p.kind).map (·.file)
      guard (room src body t.pos later (held++sections++segments))
      let out := emit src ws
      let (_,after) ← (Section.rows out true).toOption
      guard (LoadMapping.agrees ps after)
      if h : state out = expected then return ⟨out,index,(congrArg some h).trans source.symm⟩ else none

/-- Upstream resolves every searched name in the two named sections.
    A missing section makes BUILD a warning on an unmarked input. -/
def names (src : ByteArray) : E (Option (List (Nat × ByteArray))) := do
  let scope ← Section.scope src
  let some _ ← scope.lookup? ".dynamic".toUTF8 | return none
  let some _ ← scope.lookup? ".dynstr".toUTF8 | return none
  Dynamic.withNamedInput src none fun dyn _ pool => do
    let rows ← Dynamic.queryWords (format src) (dyn.file.bytes src)
    return some (← (Dynamic.pathRows rows).mapM fun (tag,i) => do return (tag,← Dynamic.queryName pool i))

def publish (src desc : ByteArray) : E ByteArray := do
  let original ← inspect src
  if original = ⟨some (some desc),[desc]⟩ then return src
  unless original = ⟨none,[]⟩ do throw stale
  let some out := first src desc | throw "no original NOTE carrier admits the resolution cache"
  return out.val

theorem publish_same (same : inspect src = .ok ⟨some (some desc),[desc]⟩) :
    publish src desc = .ok src := by simp [publish,same,bind,Except.bind,pure,Except.pure]

theorem publish_first (absent : inspect src = .ok ⟨none,[]⟩) (ok : publish src desc = .ok out) :
    ∃ i, some (state out) = requested (state src) desc (encode (format src) desc) i := by
  cases h : first src desc with
  | none => simp [publish,absent,h,bind,Except.bind,throw] at ok
  | some result =>
    have eq : result.val = out := by simpa [publish,absent,h,bind,Except.bind,pure,Except.pure] using ok
    exact eq ▸ result.property

def build (src : ByteArray) := ResolutionSearch.buildWith src (names src) (fun _ => marked src) (publish src)

end ElfTheory.CacheBuild
