import ElfTheory.CacheBuild
import Batteries.Tactic.OpenPrivate

namespace ResidualFile
open Editor Editor.Header Editor.ResolutionNote ElfTheory Acquisition
local instance : DecidableEq NoteState := fun a b => inferInstanceAs (Decidable (a = b))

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
    let out := emit src p.writes; p.realize src want = some out ∧ state out = want ∧
      out.size = src.size ∧ (∀ w ∈ p.writes, (site w).bytes out = w.2) ∧
      ∀ a ∈ p.held, a.bytes out = a.bytes src := by
  obtain ⟨license,model⟩ := ok
  obtain ⟨sz,installed,kept⟩ := p.from_room license
  refine ⟨by simp [Plan.realize,license,model],?_,sz,installed,kept⟩
  change ((noteState (emit src p.writes).size).run (emit src p.writes)) = _
  rw [sz]
  apply answer_sound _ _ _ _ model
  intro h mem
  simp only [Plan.claims,List.mem_append,List.mem_map] at mem
  rcases mem with ⟨w,m,rfl⟩ | ⟨a,m,rfl⟩
  · exact installed w m
  · exact kept a m

/-- Original subscribers to changing bytes, foreign sections, and program
    payloads outside the LOAD, PHDR and independently interpreted NOTE rows. -/
def storageFor? (old : Removal.Original src) (ss ps : Array Entry) (removed : Nat) (targets : List Area) :
    Option (List Area) := do
  let subscribed ← Removal.subscribers? src old.root old.rows targets
  let sections := (ss.toList.filter fun row => row.kind != 8 && row.base != removed).map (·.file)
  let segments := (ps.toList.filter fun row => ![1,4,6].contains row.kind).map (·.file)
  return subscribed ++ sections ++ segments

def storage? (old : Removal.Original src) (ss ps : Array Entry) (removed : Nat) (writes : Writes) :=
  let actual := writes.flatMap fun (pos,b) =>
    b.data.toList.zipIdx.filterMap fun (byte,i) => if src[pos+i]? == some byte then none else some (Area.mk (pos+i) 1)
  storageFor? old ss ps removed actual

end ResidualFile
