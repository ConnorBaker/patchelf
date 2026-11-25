import Source
import CallbackPublic

open Editor Header Dynamic FileReading CallbackSource
open private CallbackSource.namesAt CallbackSource.names_source CallbackSource.namedPath from CallbackSource

namespace FirstChoice

def Chosen (d : Domain) (g : Nat) (r : Resource) : Prop :=
  ∃ earlier later, d.gaps = earlier ++ g :: later ∧ d.offer g = some r ∧ ∀ i ∈ earlier, d.offer i = none

theorem hit (selected : Chosen d g r) : d.run = .ok r := by
  obtain ⟨earlier,later,split,works,prior⟩ := selected
  rw [first,List.findSome?_eq_some_iff.mpr ⟨earlier,g,later,split,works,prior⟩]; rfl

def NoCandidates (attempt : Except String Domain) := ∀ d, attempt = .ok d → ∀ i ∈ d.gaps, d.offer i = none

theorem miss (h : NoCandidates attempt) : ∃ e, (attempt >>= Domain.run) = .error e := by
  cases attempt with
  | error e => exact ⟨e,rfl⟩
  | ok d =>
    refine ⟨failMessage,?_⟩
    change d.run = _
    rw [first,List.findSome?_eq_none_iff.mpr (h d rfl)]; rfl

inductive Selected (s : Attempts) (g : Nat) (r : Resource) : Prop where
  | prefixHit : s.head = .ok d → Chosen d g r → Selected s g r
  | separateHit : NoCandidates s.head → s.separate = some next → next () = .ok d → Chosen d g r → Selected s g r

theorem acquired (input : prepare src path tag = .ok s) (selected : Selected s g r) :
    acquire src path tag = .ok r := by
  rw [factor,input]; change s.run = _
  cases selected with
  | prefixHit hp hg =>
    cases h : s.separate <;> simp [Attempts.run,h,hp,bind,Except.bind,hit hg]
  | separateHit empty branch prepared hg =>
    obtain ⟨err,no⟩ := miss empty
    simp only [Attempts.run,branch,no,prepared]; exact hit hg

theorem pageRefusal (input : prepare src path tag = .ok s) (selected : Selected s g r)
    (page : r.accepts request = false) :
    FirstRunpath.realize src path tag request = .error "placement does not satisfy requested page size" := by
  rw [FirstRunpath.realize,acquired input selected]; simp [bind,Except.bind,page]; rfl

/-- Check a nominated gap and its predecessors without executing the ordinary search. -/
def rank (d : Domain) (g : Nat) : Option {r : Resource // Chosen d g r} := do
  let i := d.gaps.idxOf g
  let before := d.gaps.take i
  let after := d.gaps.drop (i+1)
  let ⟨split⟩ ← verified (d.gaps = before ++ g :: after)
  let ⟨r,ok⟩ ← (d.offer g).attach
  let ⟨earlier⟩ ← verified (before.all (fun j => (d.offer j).isNone) = true)
  return ⟨r,before,after,split,ok,by simpa only [List.all_eq_true,Option.isNone_iff_eq_none] using earlier⟩

def empty (branch : Except String Domain) : Option (PLift (NoCandidates branch)) :=
  match h : branch with
  | .error _ => some ⟨by intro d hd; simp at hd⟩
  | .ok d => do
    let ⟨all⟩ ← verified (d.gaps.all (fun i => (d.offer i).isNone) = true)
    return ⟨by intro t ht; have e : d = t := Except.ok.inj ht; subst t
               simpa only [List.all_eq_true,Option.isNone_iff_eq_none] using all⟩

def select (s : Attempts) (separate : Bool) (g : Nat) : Option {r : Resource // Selected s g r} := do
  if separate then
    let ⟨noneFit⟩ ← empty s.head
    let ⟨next,ch⟩ ← s.separate.attach
    let ⟨d,ready⟩ ← Wheel.acquire (next ())
    let ⟨r,chosen⟩ ← rank d g
    return ⟨r,.separateHit noneFit ch ready chosen⟩
  let ⟨d,ready⟩ ← Wheel.acquire s.head
  let ⟨r,chosen⟩ ← rank d g
  return ⟨r,.prefixHit ready chosen⟩

def refused (s : Attempts) : Option (PLift (∃ e, s.run = .error e)) := do
  let ⟨noneFit⟩ ← empty s.head
  match h : s.separate with
  | none => return ⟨by simpa only [Attempts.run,h] using miss noneFit⟩
  | some next =>
    let ⟨secondary⟩ ← empty (next ())
    return ⟨by obtain ⟨_,prior⟩ := miss noneFit
               simpa only [Attempts.run,h,prior] using miss secondary⟩

/-- The advertised path and retained names and header reads on the selected resource's schedule. -/
structure Finishes (src path : ByteArray) (tag : Nat) (request : Option Nat) (r : Resource) : Prop where
  page : r.accepts request = true
  keep : keepsReaders src (.schedule (r.base src) r.writes) r.ranges = .ok true
  printed : ∃ proof, CallbackSource.namedPath (r.base src) r.writes path = some proof
  names : ∃ old fresh, observe src = .ok old ∧ CallbackSource.namesAt (.schedule (r.base src) r.writes) = .ok fresh ∧
    (fresh.filter (·.1 != .dynamic tag) == old && fresh.filter (·.1 == .dynamic tag) == [(.dynamic tag,path)]) = true

def consequences (src path : ByteArray) (tag : Nat) (request : Option Nat) (r : Resource) :
    Option (PLift (Finishes src path tag request r)) := do
  let view := View.schedule (r.base src) r.writes
  let ⟨page,keep⟩ ← verified (r.accepts request = true ∧ (keepsReaders src view r.ranges).toOption = some true)
  let ⟨printed,found⟩ ← (CallbackSource.namedPath (r.base src) r.writes path).attach
  let ⟨old,wo⟩ ← Wheel.acquire (observe src)
  let ⟨fresh,wf⟩ ← Wheel.acquire (CallbackSource.namesAt view)
  let ⟨names⟩ ← verified ((fresh.filter (·.1 != .dynamic tag) == old && fresh.filter (·.1 == .dynamic tag) == [(.dynamic tag,path)]) = true)
  return ⟨page,okOfSome keep,⟨printed,found⟩,⟨old,fresh,wo,wf,names⟩⟩

theorem publishes (input : prepare src path tag = .ok s) (selected : Selected s g r)
    (readers : Finishes src path tag request r) :
    FirstRunpath.realize src path tag request = .ok (emit (r.base src) r.writes) ∧
    printPath? (emit (r.base src) r.writes) = .ok (some path) := by
  obtain ⟨page,keep,⟨printed,_⟩,⟨old,fresh,ho,hf,names⟩⟩ := readers
  rw [View.schedule_eq] at keep hf
  rw [CallbackSource.names_source] at hf
  refine ⟨?_,printed.down⟩
  rw [FirstRunpath.realize,acquired input selected]
  simp only [bind,Except.bind,page,ite_true,Resource.finish,keep,ho,hf,printed.down,names,beq_self_eq_true,Bool.and_self,pure,Except.pure]

end FirstChoice
