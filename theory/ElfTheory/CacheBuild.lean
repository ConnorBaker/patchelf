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
  obtain ⟨installed,sz⟩ := OldStorage.copy_window src body pos
  simp only [Nat.min_eq_left (show pos ≤ src.size by omega),Nat.max_eq_left bound] at installed sz
  exact (OldStorage.emit_apart mid later a (sz.symm ▸ bound)
    (fun w hw => by simpa [a,Area.stop] using List.all_eq_true.mp apart w hw)).trans installed


abbrev requested (original : NoteState) (desc record : ByteArray) (index : Nat) :=
  ResolutionNote.requested original desc record none index

def first (src desc : ByteArray) : Option (Built src desc none) := do
  let o ← Removal.original? src
  let _ ← inputs o
  let p ← (Packet.acquire src desc).toOption
  guard (p.labels.va == 0)
  (← (p.attached (· == 4) fun i t => do
    let body := p.body i
    let ws := (t.pos,body)::t.writes
    let attempt := p.place none i t.pos t.va ws fun _ _ reg after => Id.run do
      let targets := (ws++reg).map fun (i,b) => Area.mk i b.size
      let some held := Removal.subscribers? src o.root o.rows targets | return false
      return room src body t.pos (t.writes++reg) (held++p.spans) &&
        (Section.rows after true).toOption.any (LoadMapping.agrees p.programs.2 ·.2)
    return attempt.toOption.join).toOption)

/-- Upstream resolves every searched name in the two named sections.
    A missing section makes BUILD a warning on an unmarked input. -/
def names (src : ByteArray) : E (Option (List (Nat × ByteArray))) := do
  let scope ← Section.scope src
  let some dyn ← scope.lookup? ".dynamic".toUTF8 | return none
  let some str ← scope.lookup? ".dynstr".toUTF8 | return none
  Dynamic.withNamedSections src dyn str fun dyn _ pool => do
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
