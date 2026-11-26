import ElfTheory.CachedReplacement
import Init.Data.Slice.Array.Lemmas
import Lean

/-! Original resources for the carrier-retaining fixed-pool fallback in CachedReplacement.
    Trace the maintained note query through its first three successful fetches (header,
    section rows and section labels). Its remaining query depends on the labels through
    the section election. The source certificate below enrolls each actual section label
    through its original terminator. Changes outside them can preserve this election.
    Run from theory via `lake env lean --run <this-file> <original> ...`. -/

namespace OriginalNoteFrame
open ElfTheory Editor Editor.Header Editor.ResolutionNote Acquisition

/-- Transport an old bounded spelling by retaining exactly its bytes through NUL. -/
theorem decoded {a : Area} (seen : StringPool.lookup (a.bytes src) i = .ok name)
    (same : (Area.mk (a.pos + i) (name.size + 1)).bytes out =
            (Area.mk (a.pos + i) (name.size + 1)).bytes src) :
    StringPool.lookup (a.bytes out) i = .ok name := by
  have ruled (b : ByteArray) : StringPool.lookup (a.bytes b) i = .ok name ↔
      (0 ∉ name.data ∧ (Area.mk (a.pos+i) (name.size+1)).bytes b = name.push 0) ∧ i+name.size < a.len := by
    simp only [Area.bytes,Area.stop]
    rw [← StringPool.lookup_iff_wire, ← Indirect.spelling_extract_iff]
    unfold Indirect.spelling
    cases StringPool.lookup (b.extract a.pos (a.pos+a.len)) i <;> simp [Except.toOption]
  simpa [ruled,same] using seen

theorem lookup {sections : Array Entry} {old new : ByteArray} (label : ByteArray)
    (same : ∀ s ∈ (sections.toSubarray 1).toList, StringPool.lookup new s.nameIndex = StringPool.lookup old s.nameIndex) :
    Section.Scope.lookup? (sections,new) label = Section.Scope.lookup? (sections,old) label := by
  simp only [Section.Scope.lookup?,Subarray.forIn_eq_forIn_toList]
  generalize (sections.toSubarray 1).toList = work at *
  induction work with
  | nil => rfl
  | cons s ss ih =>
    have head := same s (by simp)
    have tail := ih fun t m => same t (by simp [m])
    simp only [List.forIn_cons, head] at *
    cases h : StringPool.lookup old s.nameIndex with
    | error e => rfl
    | ok name =>
      by_cases test : name = label <;> simp_all [bind,pure,Except.bind,Except.pure]

def step (q : Query α) (b : ByteArray) : Query α :=
  match q with
  | .done x => .done x
  | .bytes a k => k (a.bytes b)

def rest (q : Query α) (b : ByteArray) : Nat → Query α
  | 0 => q
  | n+1 => step (rest q b n) b

theorem run_rest (q : Query α) (b : ByteArray) (n : Nat) : (rest q b n).run b = q.run b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rest]
    cases h : rest q b n <;> simpa [step,h,Query.run] using ih

-- Resolve private names in the audited modules without copying their definitions.
local macro "unfold_private " id:ident " from " mod:ident : tactic => do
  let ref := Lean.mkIdent (Lean.Name.mkNum (`_private ++ mod.getId) 0 ++ id.getId)
  `(tactic| unfold $ref)

theorem afterNames (src out : ByteArray)
    (head : src.extract 0 64 = out.extract 0 64)
    (ok : check (src.extract 0 64) = .ok ())
    (spec : tableSpec (src.extract 0 64) false = .ok t)
    (tab : (Area.mk t.pos (t.stride*t.count)).bytes out = (Area.mk t.pos (t.stride*t.count)).bytes src)
    (valid : table (⟨src.size,fun i j => ((Area.mk t.pos (t.stride*t.count)).bytes src).extract (i-t.pos) (j-t.pos)⟩ : View)
               (src.extract 0 64) false = .ok (a,ss))
    (names : Section.stringTable (src.extract 0 64) ss = .ok labelRow)
    (selected : Section.Scope.lookup? (ss,labelRow.file.bytes out) sectionName =
                Section.Scope.lookup? (ss,labelRow.file.bytes src) sectionName) :
    rest (noteState src.size) out 3 = rest (noteState src.size) src 3 := by
  simp only [Area.bytes,Area.stop] at *
  simp only [rest,step,noteState,reading,bind,ExceptT.bind,fetch,ExceptT.run,ExceptT.mk,Query.bind,
    ExceptT.bindCont,Area.bytes,Area.stop,Nat.zero_add,← head,ok,liftExcept,pure,ExceptT.pure]
  unfold_private Editor.ResolutionNote.noteEntries from Editor.ResolutionView
  simp only [spec, tab, valid, names, selected, bind, pure, ExceptT.bind, ExceptT.pure, ExceptT.mk, ExceptT.bindCont, liftExcept, Query.bind, fetch]

def head (src : ByteArray) : ByteArray := src.extract 0 64
def rows (t : TableSpec) : Area := ⟨t.pos,t.stride*t.count⟩
def view (src : ByteArray) (t : TableSpec) : View :=
  ⟨src.size,fun i j => ((rows t).bytes src).extract (i-t.pos) (j-t.pos)⟩

structure Directory (src : ByteArray) where
  spec : TableSpec
  area : Area
  entries : Array Entry
  labels : Entry
  checked : check (head src) = .ok ()
  descriptor : tableSpec (head src) false = .ok spec
  tableRead : table (view src spec) (head src) false = .ok (area,entries)
  labelRead : Section.stringTable (head src) entries = .ok labels

def Directory.names (d : Directory src) := (d.entries.toSubarray 1).toList

def Directory.stable (d : Directory src) (safe : Area → Bool) :=
  ([⟨0,64⟩,rows d.spec] ++ (rest (noteState src.size) src 3).spans src).all safe &&
  d.names.all fun s => (StringPool.lookup (d.labels.file.bytes src) s.nameIndex).toOption.any fun n =>
    safe ⟨d.labels.file.pos+s.nameIndex,n.size+1⟩

theorem state_agrees (d : Directory src) (same : d.stable safe)
    (sz : out.size = src.size) (keep : ∀ a, safe a → a.bytes out = a.bytes src) :
    state out = state src := by
  obtain ⟨areas,labels⟩ := Bool.and_eq_true_iff.mp same
  have eq := lookup (sections := d.entries) (new := d.labels.file.bytes out) (old := d.labels.file.bytes src) sectionName fun s hs => by
    have atName := List.all_eq_true.mp labels s hs
    cases h : StringPool.lookup (d.labels.file.bytes src) s.nameIndex with
    | error e => simp [h,Except.toOption] at atName
    | ok name =>
      exact decoded h (keep _ (by simpa [h,Except.toOption] using atName))
  have hHead : head src = head out := (keep ⟨0,64⟩ (List.all_eq_true.mp areas _ (by simp))).symm
  have tableEq := keep (rows d.spec) (List.all_eq_true.mp areas _ (by simp))
  have tail := afterNames src out hHead d.checked d.descriptor tableEq d.tableRead d.labelRead eq
  change (noteState out.size).run out = (noteState src.size).run src
  rw [sz,← run_rest _ out 3,tail,← run_rest _ src 3]
  exact (rest (noteState src.size) src 3).locality src out fun a m => keep a (List.all_eq_true.mp areas a (by simp [m]))

open CachedReplacement

def carriersOf (src : ByteArray) := ((carrierAreas src.size).run.run src).toOption.getD []
def guarded (src : ByteArray) (size : Nat) (l : NeededRead.Layout) := retaining (carriersOf src) (PoolUses.query size l)

def locked (src : ByteArray) (sub : substitution) (l : NeededRead.Layout) (a : Area) :=
  let extra := (guarded src src.size l).spans src
  let write := NeededPool.writableBy {l with frame := extra ++ l.frame} l.refs
    (NeededPool.Family.Demand.slot ∘ VersionEdit.demand (VersionEdit.change sub))
    ⟨0,l.pool.len⟩ (Replacement.retained src l sub)
  (List.range' a.pos a.len).all fun i => !write i

private theorem ignoring (held : List Area) (q : Query α) (v : View) : (retaining held q).run v = q.run v := by
  induction held with
  | nil => rfl
  | cons a as ih => exact ih

private theorem aux (src b : ByteArray) : Replacement.observe (guarded src) b = subscribers b := by
  simp only [Replacement.observe,subscribers,guarded,ignoring]

private theorem retainedSpans (areas : List Area) (q : Query α) (v : View) :
    (retaining areas q).spans v = areas ++ q.spans v := by
  induction areas with
  | nil => rfl
  | cons a as ih => exact congrArg (a :: ·) ih

/-- A solution licensed with the added carriers is also licensed without them. -/
private theorem ordinary_capacity (h : Replacement.Source (guarded src) src sub) :
    Replacement.Source PoolUses.query src sub := by
  obtain ⟨l,aux,route,seen,held⟩ := h
  have bounds := (NeededRead.routeWith_bounds route).2.2
  refine ⟨l,aux,route,by simpa only [guarded,ignoring] using seen,?_⟩
  obtain ⟨room,out,size,frame,roles⟩ := (NeededPool.Family.source_iff bounds).mp held
  refine (NeededPool.Family.source_iff bounds).mpr ⟨room,out,size,fun i off => frame i ?_,roles⟩
  simp only [guarded,retainedSpans,List.append_assoc,NeededPool.writableBy,List.any_append] at *
  grind

private theorem state_of_accept (original : (inspect src).toOption = some v) (yes : agrees (state src) out) : state out = state src := by
  obtain ⟨second,first⟩ := Bool.and_eq_true_iff.mp yes
  apply Prod.ext _ (of_decide_eq_true second).symm
  simpa [state_fst,original] using first

def Published (src : ByteArray) (sub : substitution) : Prop :=
  ∃ out names obs, edit? src sub = some out ∧ state out = state src ∧ roles src = some names ∧
      roles out = some (names.map fun (r,n) => (r,VersionEdit.change sub r n)) ∧
      subscribers src = some obs ∧ subscribers out = some obs

theorem from_original (d : Directory src) (free : marked src = false)
    (original : (inspect src).toOption = some v) (route : VersionOwners.route src = some l)
    (safe : d.stable (locked src sub l))
    (retainedCapacity : Replacement.Source (guarded src) src sub) :
    Published src sub := by
  obtain ⟨first,names,obs,chosen,_,old,new,before,after,_⟩ := Replacement.realizes (ordinary_capacity retainedCapacity)
  have selected := TableReplacement.fixed_success chosen
  by_cases accepted : agrees (state src) first
  · exact ⟨first,names,obs,uncached free selected accepted,state_of_accept original accepted,old,new,before,after⟩
  obtain ⟨b,names,obs,second,size,old,new,before,after,_⟩ := Replacement.realizes retainedCapacity
  obtain ⟨root,ns,r,seen,capacity⟩ := retainedCapacity
  cases Option.some.inj (r.symm.trans route)
  obtain ⟨file,done,_,frame,_⟩ := NeededPool.Family.from_resources src capacity (NeededRead.routeWith_bounds route).2.2
  have same : Replacement.apply? (guarded src) src sub = some file := by
    simpa [Replacement.apply?,Replacement.applyWith?,route,seen,Except.toOption] using done
  cases Option.some.inj (same.symm.trans second)
  have stateEq := state_agrees d safe size fun a h => NeededPool.same_window size a fun i lo hi => by
    apply frame
    have inside : i ∈ List.range' a.pos a.len := List.mem_range'.mpr ⟨i-a.pos,by dsimp [Area.stop] at hi; omega,by simp; omega⟩
    simpa using List.all_eq_true.mp h i inside
  have yes : agrees (state src) b := by simp [agrees,stateEq,original]
  refine ⟨b,names,obs,?_,stateEq,old,new,(aux ..).symm.trans before,(aux ..).symm.trans after⟩
  unfold CachedReplacement.edit?
  unfold_private ElfTheory.CachedReplacement.unmarked? from ElfTheory.CachedReplacement
  unfold_private ElfTheory.CachedReplacement.publish from ElfTheory.CachedReplacement
  unfold guarded carriersOf at second
  simp [free,selected,accepted,second,yes]

open NeededPool Coordinates

private theorem ok {x : Except String α} (h : x.toOption = some y) : x = .ok y := by cases x <;> simp_all [Except.toOption]

private def directory? (src : ByteArray) : Option (Directory src) := do
  let ⟨(),hc⟩ ← (check (head src)).toOption.attach
  let ⟨t,ht⟩ ← (tableSpec (head src) false).toOption.attach
  let ⟨(a,ss),hs⟩ ← (table (view src t) (head src) false).toOption.attach
  let ⟨l,hl⟩ ← (Section.stringTable (head src) ss).toOption.attach
  return ⟨t,a,ss,l,ok hc,ok ht,ok hs,ok hl⟩

private def covers (groups : List Choices) (q : Bytes) :=
  decide (Consistent q) && groups.all fun g => g.any fun a => a.all fun v => q.contains v

private theorem sufficient (h : covers gs q) : Compatible gs := by
  obtain ⟨consistent,all⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨q,of_decide_eq_true consistent,by simp,?_⟩
  intro g m
  obtain ⟨a,m,ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp all g m)
  exact ⟨a,m,fun i hi => by simpa using List.all_eq_true.mp ok i hi⟩

/-- For each ref try its old index and then each later original index. Construct
    and license the required coordinates without publishing a file. -/
private def capacity? (src : ByteArray) (sub : substitution) (reader : Replacement.Reader α) :
    Option (PLift (Replacement.Source reader src sub)) := do
  let ⟨l,hl⟩ ← (VersionOwners.route src).attach
  let ⟨aux,ha⟩ ← ((reader src.size l).run src).toOption.attach
  let lay := {l with frame := (reader src.size l).spans src ++ l.frame}
  let demand := VersionEdit.demand (VersionEdit.change sub)
  let keep := Replacement.retained src l sub
  let window := Area.mk 0 l.pool.len
  let write := writableBy lay l.refs (Family.Demand.slot ∘ demand) window keep
  let licensed := license src.size (fun i => src[i]?.getD 0) write
  let mut q : Bytes := []
  for r in l.refs do
    let i ← Word.readAt src r.word.pos r.word.len
    let old ← r.name src
    let name := VersionEdit.change sub r.role old
    let places := if old == name then [i] else List.range' i (r.pool.len-i)
    let bytes ← places.findSome? fun j => do
      let a ← Spelling.requirements r.pool.pos r.pool.len j name
      let b := Word.requestAt r.word.pos j r.word.len ++ a
      guard (b.all licensed)
      return b
    q := bytes ++ q
  let groups := l.refs.map (Family.options src lay l.refs demand window keep)
  if h : covers groups q then return ⟨⟨l,aux,hl,ok ha,by simp [Area.stop],sufficient h⟩⟩ else none

def replaceOld (name : String) (x : ByteArray) := if x == "NopeX".toUTF8 then name.toUTF8 else x

def checkOriginal (src : ByteArray) (name : String) : Option (PLift (Published src (replaceOld name))) := do
  let sub := replaceOld name
  let d ← directory? src
  let ⟨l,route⟩ ← (VersionOwners.route src).attach
  let ⟨_,seen⟩ ← (inspect src).toOption.attach
  let ⟨kept⟩ ← capacity? src sub (guarded src)
  if h : marked src = false ∧ d.stable (locked src sub l) then
    return ⟨from_original d h.1 seen route h.2 kept⟩
  else none
end OriginalNoteFrame

def main (files : List String) : IO Unit := do
  for file in files do
    let src ← IO.FS.readBinFile file
    for name in ["NopeY","Nop"] do
      IO.println s!"{name}: {(OriginalNoteFrame.checkOriginal src name).isSome}"
#print axioms OriginalNoteFrame.from_original
