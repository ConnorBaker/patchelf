import ElfTheory.CachedReplacement

/-! Original resources for the carrier-retaining fixed-pool fallback. The file's
    directory, each original section label and the continuation from their election
    determine its note observations. Run from theory with `lake env lean --run`. -/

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

structure Directory (src : ByteArray) where
  header : ByteArray
  entries : Array Entry
  labels : Area
  read : (sectionDirectory src.size).run.run src = .ok (header,entries,labels)

def Directory.remaining (d : Directory src) :=
  selectedViews src.size d.header (Section.Scope.lookup? (d.entries,d.labels.bytes src) sectionName)

def Directory.stable (d : Directory src) (safe : Area → Bool) :=
  ((sectionDirectory src.size).run.spans src ++ d.remaining.run.spans src ++
    (carriers src.size fetch).run.spans src).all safe &&
  (d.entries.toSubarray 1).toList.all fun s => (StringPool.lookup (d.labels.bytes src) s.nameIndex).toOption.any fun n =>
    safe ⟨d.labels.pos+s.nameIndex,n.size+1⟩

private theorem elected (d : Directory src) (b : ByteArray)
    (h : (sectionDirectory src.size).run.run b = .ok (d.header,d.entries,d.labels)) :
    (reading src.size).run.run b =
      (selectedViews src.size d.header (Section.Scope.lookup? (d.entries,d.labels.bytes b) sectionName)).run.run b := by
  change ((sectionDirectory src.size).run.bind _).run b = _
  rw [Query.run_bind,h]
  rfl

theorem state_agrees (d : Directory src) (same : d.stable safe)
    (sz : out.size = src.size) (keep : ∀ a, safe a → a.bytes out = a.bytes src) :
    state out = state src := by
  obtain ⟨areas,labels⟩ := Bool.and_eq_true_iff.mp same
  have eq := lookup (sections := d.entries) (new := d.labels.bytes out) (old := d.labels.bytes src) sectionName fun s hs => by
    have atName := List.all_eq_true.mp labels s hs
    cases h : StringPool.lookup (d.labels.bytes src) s.nameIndex with
    | error e => simp [h,Except.toOption] at atName
    | ok name => exact decoded h (keep _ (by simpa [h,Except.toOption] using atName))
  simp only [List.all_append,Bool.and_eq_true] at areas
  have sameQuery {α} (q : Query α) (holds : (q.spans src).all safe) :=
    q.locality src out fun a h => keep a (List.all_eq_true.mp holds a h)
  obtain ⟨⟨dir,tail⟩,payload⟩ := areas
  have fresh := (sameQuery _ dir).trans d.read
  have rest := sameQuery _ tail
  have carriersEq := sameQuery _ payload
  have readings : (reading src.size).run.run out = (reading src.size).run.run src := by
    rw [elected d out fresh,elected d src d.read,eq]
    exact rest
  have components (b : ByteArray) : (noteState src.size).run b =
      (((reading src.size).run.run b).toOption, ((carriers src.size fetch).run.run b).toOption) := by
    simp only [noteState,bind,Query.run_bind]; rfl
  change (noteState out.size).run out = (noteState src.size).run src
  rw [sz,components,components,readings,carriersEq]

open CachedReplacement

def carriersOf (src : ByteArray) := ((carrierAreas src.size).run.run src).toOption.getD []
def guarded (src : ByteArray) (size : Nat) (l : NeededRead.Layout) := retaining (carriersOf src) (PoolUses.query size l)

def locked (src : ByteArray) (sub : substitution) (l : NeededRead.Layout) (a : Area) :=
  let extra := (guarded src src.size l).spans src
  let write := NeededPool.writableBy {l with frame := extra ++ l.frame} l.refs
    (NeededPool.Family.Demand.slot ∘ VersionEdit.demand (VersionEdit.change sub))
    ⟨0,l.pool.len⟩ (Replacement.retained src l sub)
  (List.range' a.pos a.len).all fun i => !write i

private theorem aux (src b : ByteArray) : Replacement.observe (guarded src) b = subscribers b := by
  simp only [Replacement.observe,subscribers,guarded,retaining_run]

/-- A solution licensed with the added carriers is also licensed without them. -/
private theorem ordinary_capacity (h : Replacement.Source (guarded src) src sub) :
    Replacement.Source PoolUses.query src sub := by
  obtain ⟨l,aux,route,seen,held⟩ := h
  have bounds := (NeededRead.routeWith_bounds route).2.2
  refine ⟨l,aux,route,by simpa only [guarded,retaining_run] using seen,?_⟩
  obtain ⟨room,out,size,frame,roles⟩ := (NeededPool.Family.source_iff bounds).mp held
  refine (NeededPool.Family.source_iff bounds).mpr ⟨room,out,size,fun i off => frame i ?_,roles⟩
  simp only [guarded,heldSpans,List.append_assoc,NeededPool.writableBy,List.any_append] at *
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
  exact ⟨b,names,obs,uncached_retained free selected accepted same yes,stateEq,old,new,
    (aux ..).symm.trans before,(aux ..).symm.trans after⟩

open NeededPool Coordinates

private theorem ok {x : Except String α} (h : x.toOption = some y) : x = .ok y := by cases x <;> simp_all [Except.toOption]

private def directory? (src : ByteArray) : Option (Directory src) := do
  let ⟨(head,ss,labels),h⟩ ← ((sectionDirectory src.size).run.run src).toOption.attach
  return ⟨head,ss,labels,ok h⟩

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
