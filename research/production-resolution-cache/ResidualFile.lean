import OccurrenceErase
import Batteries.Tactic.OpenPrivate
import Editor.ResolutionErase
import ElfTheory.CachedReplacement
import ElfTheory.CacheBuild

namespace ResidualFile
open Editor Editor.Header Editor.ResolutionNote ElfTheory Acquisition
local instance : DecidableEq NoteState := fun a b => inferInstanceAs (Decidable (a = b))
open private unreferenced from Editor.ResolutionErase

abbrev site (w : Nat × ByteArray) : Area := ⟨w.1,w.2.size⟩
def apart (w v : Nat × ByteArray) := w.1+w.2.size ≤ v.1 ∨ v.1+v.2.size ≤ w.1
instance (w v : Nat × ByteArray) : Decidable (apart w v) := by unfold apart; infer_instance

/-- Interpret only known regions of the proposed directory and payloads. -/
def answer (claims : List (Area × ByteArray)) : Query α → Option α
  | .done x => some x
  | .bytes a k => do
    let (_,b) ← claims.find? (fun (s,_) => s.pos == a.pos && s.len == a.len)
    answer claims (k b)

theorem answer_sound (q : Query α) (claims : List (Area × ByteArray)) (out : ByteArray)
    (bound : ∀ h ∈ claims, h.1.bytes out = h.2) (ok : answer claims q = some x) : q.run out = x := by
  induction q with
  | done v => simpa [answer,Query.run] using ok
  | bytes a k ih =>
    cases found : claims.find? (fun h => h.1.pos == a.pos && h.1.len == a.len) with
    | none => simp [answer,found] at ok
    | some v =>
      obtain ⟨⟨p,l⟩,bytes⟩ := v
      obtain ⟨rfl,rfl⟩ := (by simpa only [Bool.and_eq_true,beq_iff_eq] using List.find?_some found : p = a.pos ∧ l = a.len)
      have val := bound _ (List.mem_of_find?_eq_some found)
      simp only [Query.run,View.area_source]
      rw [show a.bytes out = bytes from val]
      exact ih _ (by simpa [answer,found] using ok)

structure Plan where
  writes : Writes
  held : List Area

def Plan.claims (p : Plan) (src : ByteArray) :=
  p.writes.map (fun w => (site w,w.2)) ++ p.held.map (fun a => (a,a.bytes src))

def Plan.room (p : Plan) (src : ByteArray) :=
  decide (p.writes.Pairwise apart) && p.writes.all (fun w => (site w).stop ≤ src.size) &&
  p.held.all (fun a => a.stop ≤ src.size) && preserves src p.held p.writes

theorem installed (src : ByteArray) (ws : Writes) (pieces : ws.Pairwise apart)
    (ends : ∀ w ∈ ws, (site w).stop ≤ src.size) :
    (emit src ws).size = src.size ∧ ∀ w ∈ ws, (site w).bytes (emit src ws) = w.2 := by
  induction ws generalizing src with
  | nil => simp [emit]
  | cons w ws ih =>
    obtain ⟨pos,b⟩ := w
    have bound := ends (pos,b) (.head _)
    let mid := b.copySlice 0 src pos b.size
    have sz : mid.size = src.size := by
      obtain ⟨pre,old,post,_,width,hs,hw⟩ := splitWrite src b pos bound
      change (b.copySlice 0 src pos b.size).size = src.size
      rw [← hw,← hs]; simp [width]
    obtain ⟨later,tail⟩ := List.pairwise_cons.mp pieces
    obtain ⟨n,each⟩ := ih mid tail (fun v m => sz ▸ ends v (.tail _ m))
    refine ⟨n.trans sz,fun v hv => ?_⟩
    rcases List.mem_cons.mp hv with rfl | m
    · apply (CacheBuild.from_room (src := src) (body := b) (pos := pos) (later := ws) (held := []) ?_).1
      simpa [CacheBuild.room,preserves,List.all_eq_true,apart,site,Area.stop] using And.intro bound later
    · exact each _ m

def Plan.capacity (p : Plan) (src : ByteArray) (want : NoteState) : Prop :=
  p.room src ∧ answer (p.claims src) (noteState src.size) = some want

def Plan.realize (p : Plan) (src : ByteArray) (want : NoteState) :=
  if p.room src && decide (answer (p.claims src) (noteState src.size) = some want)
  then some (emit src p.writes) else none

/-- Geometry and original read permissions alone determine the bytes of every
    installed and retained region, independently of the desired note reading. -/
theorem Plan.from_room (p : Plan) (license : p.room src) :
    let out := emit src p.writes
    out.size = src.size ∧ (∀ w ∈ p.writes, (site w).bytes out = w.2) ∧
      ∀ a ∈ p.held, a.bytes out = a.bytes src := by
  obtain ⟨⟨⟨split,ends⟩,held⟩,read⟩ := (by simpa only [Plan.room,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] using license : ((_ ∧ _) ∧ _) ∧ _)
  obtain ⟨sz,written⟩ := installed src p.writes split ends
  exact ⟨sz,written,fun a m => OldStorage.emit_keeps src p.writes p.held a read m (held a m)⟩

theorem Plan.from_capacity (p : Plan) (ok : p.capacity src want) :
    ∃ out, p.realize src want = some out ∧ state out = want ∧
      out.size = src.size ∧ (∀ w ∈ p.writes, (site w).bytes out = w.2) ∧
      ∀ a ∈ p.held, a.bytes out = a.bytes src := by
  obtain ⟨license,model⟩ := ok
  obtain ⟨sz,installed,kept⟩ := p.from_room license
  refine ⟨_,by simp [Plan.realize,license,model],?_,sz,installed,kept⟩
  change ((noteState (emit src p.writes).size).run (emit src p.writes)) = _
  rw [sz]
  apply answer_sound _ _ _ _ model
  intro h mem
  simp only [Plan.claims,List.mem_append,List.mem_map] at mem
  rcases mem with ⟨w,m,rfl⟩ | ⟨a,m,rfl⟩
  · exact installed w m
  · exact kept a m

private def zero (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

/-- Keep original section ordinals and LOADs. The chosen runtime occurrence can
    have a distinct file origin from the named packet. The old named packet
    can be cleared. A subscriber requiring its former bytes can veto that request. -/
def bind? (src : ByteArray) (meaning : OccurrenceErase.Meaning) (extra : List Area := []) (clearNamed := true) : Option Plan := do
  let o ← Removal.original? src
  let f := format src
  let [named] := meaning.1.filter (·.frame.isSome) | none
  let ((pt,ps),(st,ss)) ← (readDirectory src).toOption
  let s ← (Section.namedEntry src sectionName).toOption
  guard (named.consumed && named.bytes == s.file.bytes src && s.kind == 7 &&
    (← (unreferenced f src ss ((s.base-st.pos)/f.stride false)).toOption))
  let (_,segments) ← ((carriers src.size pure).run.run src).toOption
  let mut program : Writes := []
  let mut data : Writes := []
  let mut kept : List Area := []
  for ((p,(_,worlds)),(record,pages)) in ((ps.toList.filter (·.kind == 4)).zip segments).zip meaning.2 do
    let newSize ← OccurrenceErase.programWidth p.file.len record pages
    let some r := record.frame | do
      kept := p.file :: worlds.reduceOption ++ kept
      continue
    let mapped := worlds.reduceOption
    let sources := p.file :: mapped
    let base := p.base-pt.pos
    if OccurrenceErase.omitCarrier record pages then
      program := (base,zero (f.stride true)) :: program
    else
      guard (!mapped.isEmpty)
      let field := f.putWord base
      program := field (f.rowSize true) newSize :: field f.memorySize newSize :: program
      if r.pos == 0 then
        let pa ← (f.read src (p.base+f.physical) f.width).toOption
        guard (p.file.pos+r.len < f.limit && pa+r.len < f.limit && p.va+r.len < f.limit)
        program := field (f.rowOffset true) (p.file.pos+r.len) :: field (f.rowAddress true) (p.va+r.len) ::
          field f.physical (pa+r.len) :: program
        kept := (sources.map fun a => ⟨a.pos+r.len,newSize⟩) ++ kept
      else if r.stop == record.bytes.size then
        kept := (sources.map fun a => ⟨a.pos,newSize⟩) ++ kept
      else
        guard (mapped.all (· == p.file))
        data := (p.file.pos,record.foreign) :: data
  let directory := emit (st.bytes src) [(s.base-st.pos,zero (f.stride false))]
  let retired := if clearNamed then [(s.file.pos,zero s.file.len)] else []
  let writes := [(pt.pos,emit (pt.bytes src) program),(st.pos,directory)] ++ retired ++ data
  let actual := writes.flatMap fun (pos,b) =>
    b.data.toList.zipIdx.filterMap fun (byte,i) => if src[pos+i]? == some byte then none else some (Area.mk (pos+i) 1)
  let subscribed ← Removal.subscribers? src o.root o.rows actual
  let sections := (ss.toList.filter fun row => row.kind != 8 && row.base != s.base).map (·.file)
  let segments := (ps.toList.filter fun row => ![1,4,6].contains row.kind).map (·.file)
  let retainedNamed := if clearNamed then [] else [s.file]
  return ⟨writes,⟨0,64⟩ :: retainedNamed ++ extra ++ subscribed ++ sections ++ segments ++ kept⟩

def erase? (src : ByteArray) (extra : List Area := []) (clearNamed := true) := do
  let m ← OccurrenceErase.interpret src
  let plan ← bind? src m extra clearNamed
  plan.realize src (OccurrenceErase.residual m)

/-- The target and region bindings are elected on the input. Whether the
    named and mapped readers can be satisfied uses only the planned directories,
    prescribed payloads, and finite retained input regions. -/
theorem from_source (read : OccurrenceErase.interpret src = some m) (bound : bind? src m extra clearNamed = some p)
    (available : p.capacity src (OccurrenceErase.residual m)) : ∃ out, erase? src extra clearNamed = some out ∧
      state out = OccurrenceErase.residual m ∧ out.size = src.size ∧
      (∀ w ∈ p.writes, (site w).bytes out = w.2) ∧ ∀ a ∈ p.held, a.bytes out = a.bytes src := by
  obtain ⟨out,done,ret⟩ := p.from_capacity available
  exact ⟨out,by simp [erase?,read,bound,done],ret⟩

end ResidualFile
