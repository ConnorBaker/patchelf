module
public import Patchelf.Elf.StoredRunpathRemoval
@[expose] public section
namespace Patchelf.Elf.ClassView.StoredRunpath
open StoredNeeded

/-- Preserve the active nonpath prefix and the original residual record. -/
def Read.stopFrame (r : Read) (ss : List Span) :=
  r.removalFrame ss ++
    [⟨r.head.dyn.file.pos,(r.rows.filter DynamicRows.retained).length*r.head.v.format.dynamic.size⟩,
     ⟨r.head.dyn.file.pos+r.rows.length*r.head.v.format.dynamic.size,r.head.v.format.dynamic.size⟩]

/-- Two representations of the same end-of-active-prefix observation. -/
def Read.stopWords (r : Read) (src : ByteArray) (copyResidual : Bool) : Words :=
  let f := r.head.v.format
  let atStop := r.head.dyn.file.pos+(r.rows.filter DynamicRows.retained).length*f.dynamic.size
  if copyResidual then
    [(⟨atStop,f.dynamic.size⟩,
      (Span.mk (r.head.dyn.file.pos+r.rows.length*f.dynamic.size) f.dynamic.size).bytes src)]
  else
    let tag := f.dynamic.locate .tag atStop
    [(tag,encode f tag.len 0)]

structure StopPlan (src : ByteArray) where
  source : Read
  trace : List Span
  reading : read src = .ok (source,trace)
  copyResidual : Bool
  licensed : Licensed src (source.stopWords src copyResidual) (source.stopFrame trace)
  scan : Prefix src (source.stopWords src copyResidual) (source.stopFrame trace)
    source.head (source.rows.filter DynamicRows.retained)

def checkStop (src : ByteArray) (r : Read) (ss : List Span) (reading : read src = .ok (r,ss))
    (copyResidual : Bool) : Except String (StopPlan src) := do
  let ws := r.stopWords src copyResidual
  let frame := r.stopFrame ss
  if licensed : Licensed src ws frame then
    let some scan := prefix? src ws frame r.head (r.rows.filter DynamicRows.retained)
      | throw "source prefix requires a different path removal"
    return ⟨r,ss,reading,copyResidual,licensed,scan.down⟩
  else throw "terminator choice conflicts with an elected source read"

def stopPlan (src : ByteArray) : Except String (StopPlan src) := do
  match reading : read src with
  | .error e => throw e
  | .ok (r,ss) =>
    match checkStop src r ss reading true with
    | .ok p => return p
    | .error _ => checkStop src r ss reading false

def StopPlan.output (p : StopPlan src) := emit src (p.source.stopWords src p.copyResidual)

theorem StopPlan.fresh (p : StopPlan src) :
    read p.output = .ok (⟨p.source.head,p.source.rows.filter DynamicRows.retained,p.source.sym,p.source.names⟩,p.trace) := by
  obtain ⟨roots,_,sym,ns⟩ := read_parts p.reading
  apply read_emit roots (fun s mem => by simp [Read.stopFrame,Read.removalFrame,mem]) p.licensed p.scan
  · simpa [Header.symbol_filter_paths] using sym
  · simp [Read.stopFrame,Read.removalFrame]
  · simp [Read.stopFrame,Read.removalFrame]
  · exact ns

theorem StopPlan.frame (p : StopPlan src) (mem : s ∈ p.source.stopFrame p.trace) :
    s.bytes p.output = s.bytes src := emit_read p.licensed mem

/-- A finite condition on the original source and one of the two proposed
representations, independent of any emitted-file check. -/
def StopReady (src : ByteArray) (r : Read) (ss : List Span) (copyResidual : Bool) : Prop :=
  Licensed src (r.stopWords src copyResidual) (r.stopFrame ss) ∧
    (prefix? src (r.stopWords src copyResidual) (r.stopFrame ss) r.head
      (r.rows.filter DynamicRows.retained)).isSome

theorem checkStop_useful (reading : read src = .ok (r,ss)) (ready : StopReady src r ss copyResidual) :
    ∃ p, checkStop src r ss reading copyResidual = .ok p := by
  obtain ⟨licensed,copied⟩ := ready
  cases checked : prefix? src (r.stopWords src copyResidual) (r.stopFrame ss) r.head
      (r.rows.filter DynamicRows.retained) with
  | none => simp [checked] at copied
  | some proof =>
    simp only [checkStop,licensed,dif_pos,checked]
    exact ⟨_,rfl⟩

theorem stopPlan_useful (reading : read src = .ok (r,ss))
    (ready : StopReady src r ss true ∨ StopReady src r ss false) :
    ∃ p, stopPlan src = .ok p := by
  unfold stopPlan
  split
  · rename_i e bad; simp [reading] at bad
  · rename_i pair got
    have eq := Except.ok.inj (got.symm.trans reading)
    cases eq
    cases first : checkStop src r ss got true with
    | ok p => exact ⟨p,rfl⟩
    | error e =>
      cases ready with
      | inl yes =>
        obtain ⟨p,ok⟩ := checkStop_useful got yes
        simp [first] at ok
      | inr yes => exact checkStop_useful got yes

/-- Source-only union usefulness for the actual two-representation choice. -/
theorem stopChoice_useful (reading : read src = .ok (r,ss))
    (ready : StopReady src r ss true ∨ StopReady src r ss false) :
    ∃ p, stopPlan src = .ok p ∧
      read p.output = .ok (⟨r.head,r.rows.filter DynamicRows.retained,r.sym,r.names⟩,ss) := by
  obtain ⟨p,computed⟩ := stopPlan_useful reading ready
  have same := Except.ok.inj (p.reading.symm.trans reading)
  have srcEq : p.source = r := congrArg Prod.fst same
  have traceEq : p.trace = ss := congrArg Prod.snd same
  exact ⟨p,computed,by simpa only [srcEq,traceEq] using p.fresh⟩

/-- Absence is an exact identity. Otherwise try the licensed residual copy,
then the smaller tag clear; ordinary compaction remains a separate fallback. -/
def removeStop (src : ByteArray) : Except String ByteArray := do
  let (r,_) ← read src
  if r.rows.all DynamicRows.retained then return src
  let p ← stopPlan src
  return p.output

theorem removeStop_useful (reading : read src = .ok (r,ss))
    (present : r.rows.all DynamicRows.retained = false)
    (ready : StopReady src r ss true ∨ StopReady src r ss false) :
    ∃ p : StopPlan src, removeStop src = .ok p.output ∧
      read p.output = .ok (⟨r.head,r.rows.filter DynamicRows.retained,r.sym,r.names⟩,ss) := by
  obtain ⟨p,computed,fresh⟩ := stopChoice_useful reading ready
  exact ⟨p,by simp [removeStop,reading,present,computed,Bind.bind,Except.bind,Pure.pure,Except.pure],fresh⟩

theorem removeStop_absent (reading : read src = .ok (r,ss))
    (absent : r.rows.all DynamicRows.retained = true) : removeStop src = .ok src := by
  simp [removeStop,reading,absent,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem removeStop_again (p : StopPlan src) : removeStop p.output = .ok p.output := by
  apply removeStop_absent p.fresh
  apply List.all_eq_true.mpr
  intro row mem
  exact (List.mem_filter.mp mem).2

def removePreferred (src : ByteArray) : Except String ByteArray :=
  match removeStop src with
  | .ok out => .ok out
  | .error _ => remove src

theorem removePreferred_again (p : StopPlan src) : removePreferred p.output = .ok p.output := by
  simp only [removePreferred,removeStop_again]

end Patchelf.Elf.ClassView.StoredRunpath
