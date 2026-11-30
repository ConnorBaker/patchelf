import Editor.ResolutionErase
import ElfTheory.CacheEdit
import ElfTheory.LoadMapping
import ElfTheory.TableReplacement

namespace ElfTheory.CachedReplacement
open Editor Editor.Header Editor.ResolutionNote Acquisition

abbrev substitution := ByteArray → ByteArray
abbrev roles := VersionOwners.Runtime.observe
abbrev subscribers := Replacement.observe PoolUses.query

def storage (src : ByteArray) (_ _ : Array Entry) (targets : List Area) : E (List Area) := do
  let some o := Removal.original? src | throw "unavailable cache owners"
  let some spans := Removal.subscribers? src o.root o.rows targets | throw "uninspected cache storage"
  return spans

def retaining (as : List Area) (q : Acquisition.Query α) : Acquisition.Query α :=
  as.foldr (fun a rest => .bytes a fun _ => rest) q

def markedReader (held : List Area) (size : Nat) (l : NeededRead.Layout) :=
  retaining held ((show Acquisition.Reading _ from do
    let v ← ResolutionNote.reading size
    let aux ← ExceptT.mk (PoolUses.query size l)
    return (v,aux)).run)

def cached? (src : ByteArray) (sub : substitution) : Option ByteArray := do
  let _ ← (ResolutionNote.inspect src).toOption
  let names ← roles src
  let change := names.any fun (role,n) => VersionEdit.change sub role n != n
  if !change then
    let out ← TableReplacement.edit? src sub
    guard (out == src)
    return src
  let aux ← subscribers src
  let (cleared,held) ← (ResolutionNote.eraseWith (storage src) src).toOption
  guard (roles cleared == some names && subscribers cleared == some aux)
  let grow := fun _ : Unit => do
    let out ← TableReplacement.grow? cleared (VersionEdit.change sub)
    let (_,old) ← (Section.rows src true).toOption
    let (_,new) ← (Section.rows out true).toOption
    guard (LoadMapping.agrees old new)
    return out
  let out ← Replacement.apply? (markedReader held) cleared sub <|> grow ()
  guard ((ResolutionNote.inspect out).toOption == some ⟨none,[]⟩ && held.all (fun a => a.bytes out == a.bytes src))
  return out

def agrees (before : NoteState) (out : ByteArray) : Bool :=
  let after := state out
  decide (before.2 = after.2) && match before.1 with
    | some original => decide (after.1 = some original)
    | none => !ResolutionNote.marked out

private def publish (before : NoteState) (out : ByteArray) : Option {b // agrees before b} :=
  if h : agrees before out then some ⟨out,h⟩ else none

private def unmarked? (src : ByteArray) (sub : substitution) (before : NoteState) := do
  let accept := publish before
  let fixed := fun (held : List Area) z l => retaining held (PoolUses.query z l)
  (TableReplacement.edit? src sub).bind accept <|> (do
    let held := ((carrierAreas src.size).run.run src).toOption.getD []
    (Replacement.apply? (fixed held) src sub).bind accept <|>
      TableReplacement.growWith? src (VersionEdit.change sub) held accept)

def edit? (src : ByteArray) (sub : substitution) :=
  if ResolutionNote.marked src then cached? src sub else
    Subtype.val <$> unmarked? src sub (state src)

def filterSchedule? (src mid : ByteArray) (rule : Removal.Filter) : Option (CacheEdit.RetainedSchedule mid) := do
  let names ← roles src
  let aux ← subscribers src
  let needs ← Removal.runtimeVersions? src true
  let indices ← Removal.symbolAssociations? src true
  guard (roles mid == some names && subscribers mid == some aux && Removal.runtimeVersions? mid true == some needs &&
    Removal.symbolAssociations? mid true == some indices)
  let p ← Removal.filterPlan? mid rule
  CacheEdit.retained? mid [(p.input.root.named.file.pos,p.raw)]

def remove? (src : ByteArray) (rule : Removal.Filter) : Option ByteArray := do
  match (ResolutionNote.elected src).toOption with
  | none => match rule with | .needed us => Removal.edit? src us | .paths => none
  | some ⟨none,[]⟩ =>
    match rule with
    | .needed us => Removal.edit? src us
    | .paths => Removal.filter? src .paths <|> Removal.pathless? src
  | some _ =>
    if let .needed us := rule then
      let o ← Removal.original? src true
      if !o.lines.any (·.any us.contains) then return src
    let original := CacheEdit.invalidateWith? src (fun mid => filterSchedule? src mid rule) CacheEdit.residualErase? true
    match rule with
    | .needed _ => original
    | .paths => original <|> (pathErase (storage src) src).toOption

abbrev removePaths? (src : ByteArray) := remove? src .paths

theorem removePaths_uncached (free : ResolutionNote.inspect src = .ok ⟨none,[]⟩) :
    removePaths? src = (Removal.filter? src .paths <|> Removal.pathless? src) := by
  simp [removePaths?,remove?,ResolutionNote.elected_of_inspect free,Except.toOption]

open Removal in
private theorem remove_winner (p : FilterResult src rule) (win : filterPlan? src rule = some p)
    (free : ResolutionNote.inspect src = .ok ⟨none,[]⟩) :
    ∃ out, remove? src rule = some out ∧ p.Published out := by
  obtain ⟨out,hit,done⟩ := p.publishes win
  exact ⟨out,by cases rule <;> simp [remove?,Removal.edit?,ResolutionNote.elected_of_inspect free,Except.toOption,hit],done⟩

open Removal in
theorem remove_from_grant (o : Original src true) (g : Grant o rule rs to ds full)
    (free : ResolutionNote.inspect src = .ok ⟨none,[]⟩) :
    ∃ p out, filterPlan? src rule = some p ∧ p.input = o ∧ remove? src rule = some out ∧
      p.Published out ∧ (full = true → p.full = true) ∧ runtimeVersions? out true = some ds := by
  obtain ⟨p,win,order⟩ := g.plan
  obtain ⟨out,hit,done⟩ := remove_winner p win free
  exact ⟨p,out,win,Option.some.inj (p.input.selected.symm.trans o.selected),hit,done,order,
    done.versions.trans (by simp [runtimeVersions?,readDirectory?,o.selected,g.prior,Except.toOption])⟩

open Removal in
theorem remove_uncached_versions (free : ResolutionNote.inspect src = .ok ⟨none,[]⟩)
    (h : FilterSource src rule) : ∃ out, remove? src rule = some out ∧ runtimeVersions? out true = runtimeVersions? src true := by
  obtain ⟨p,win,_⟩ := h.plan
  obtain ⟨out,hit,done⟩ := remove_winner p win free
  exact ⟨out,hit,done.versions⟩

/-- Filtering needs the original rows, their concrete encoded image, and a frame for
    both writes. Each elected runtime record can refer to the named descriptor. -/
theorem remove_from (o : Removal.Original src true) (rule : Removal.Filter)
    (read : ResolutionNote.elected src = .ok ⟨some (some desc),active⟩)
    (changes : match rule with | .needed ns => o.lines.any (·.any ns.contains) = true | .paths => True)
    (erase : Writes) (erased : CacheEdit.residualErase? src = some (erase,ignored))
    (originalNotes : OccurrenceErase.remaining src = some (ResolutionNote.state (View.schedule src erase)))
    (f : Removal.Original (emit src erase) true) (rows : o.rows = f.rows) (tables : o.tables = f.tables)
    (lines : o.lines = f.lines) (named : o.root.named.file = f.root.named.file)
    (runtime : o.root.named.va = f.root.named.va) (format : o.root.f = f.root.f) (machine : o.root.machine = f.root.machine) (mapping : LoadMapping.agrees o.root.programs f.root.programs)
    (names : roles src = some ns) (owners : roles (emit src erase) = some ns)
    (other : subscribers src = some aux) (kept : subscribers (emit src erase) = some aux)
    (beforeInfo : Removal.symbolAssociations? src true = some indices) (afterInfo : Removal.symbolAssociations? (emit src erase) true = some indices)
    (beforeNeed : Removal.runtimeVersions? src true = some needs) (afterNeed : Removal.runtimeVersions? (emit src erase) true = some needs)
    (cap : Removal.FilterSource (emit src erase) rule)
    (ws : Writes) (image : ws = [(f.root.named.file.pos,(f.filterImage rule).bytes)])
    (noteFrame : let mid := emit src erase; let trace := (ResolutionNote.noteState mid.size).spans mid
      (∀ a ∈ trace, a.stop ≤ mid.size) ∧ preserves mid trace ws)
    (sites : Removal.subscribers? src o.root o.rows (CacheEdit.targets (erase ++ ws)) = some areas)
    (bound : ∀ a ∈ areas, a.stop ≤ src.size) (frame : preserves src areas (erase ++ ws)) :
    let out := emit src (erase ++ ws)
    remove? src rule = some out ∧ OccurrenceErase.remaining src = some (ResolutionNote.state out) ∧
    (∀ a ∈ areas, a.bytes out = a.bytes src) ∧
    ∃ rs, Removal.observe out true = some (rs,rule.lines o.lines) ∧
      rs.dropLast = o.survivors rule := by
  obtain ⟨p,choice,raw,order⟩ := cap.plan
  have same := Option.some.inj (p.input.selected.symm.trans f.selected)
  have writes : [(p.input.root.named.file.pos,p.raw)] = ws := by rw [image,raw,same]
  have emitted : emit (emit src erase) ws = p.output := by
    rw [←writes]; rfl
  obtain ⟨h,hws⟩ := CacheEdit.retained_from_trace (emitted ▸ p.capture.1) noteFrame.1 noteFrame.2
  have chosen : filterSchedule? src (emit src erase) rule = some ⟨ws,h⟩ := by
    simp [filterSchedule?,names,owners,other,kept,beforeNeed,afterNeed,beforeInfo,afterInfo,choice,writes,hws,guard]
  have joined : CacheEdit.invalidateWith? src (filterSchedule? src · rule) CacheEdit.residualErase? true =
      some (emit src (erase ++ ws)) := by
    simp [CacheEdit.invalidateWith?,CacheEdit.invalidateAt?,o.selected,erased,originalNotes,f.selected,chosen,sites,frame,guard]
    rw [ite_eq_left ⟨⟨⟨⟨⟨rows,tables⟩,lines⟩,named⟩,runtime⟩,mapping⟩,ite_eq_left bound]
    rfl
  refine ⟨?_,CacheEdit.invalidateWith_notes joined,fun a m => OldStorage.emit_keeps src _ _ a frame m (bound a m),p.after,?_,?_⟩
  · cases rule with
    | paths => simp [remove?,read,Except.toOption,joined]
    | needed us =>
      change o.lines.any (·.any us.contains) = true at changes
      obtain ⟨xs,mem,n,inRow,wanted⟩ : ∃ xs ∈ o.lines, ∃ n ∈ xs, n ∈ us := by simpa using changes
      have live : ¬ ∀ xs ∈ o.lines, ∀ n ∈ xs, n ∉ us := fun h => h xs mem n inRow wanted
      simpa [remove?,read,Except.toOption,o.selected,live] using joined
  · have both : emit src (erase ++ ws) = p.output := (List.foldl_append ..).trans emitted
    rw [both,p.realizes.2.2.1,p.wanted,same,lines]
  · rw [same] at order
    rw [order]
    unfold Removal.Original.survivors
    have address : o.root.addressed = f.root.addressed := by
      simp only [Removal.Roots.addressed,format,machine,runtime]
    rw [address,rows,tables]

/-- Any prior public choice retaining the original note interpretation still wins. -/
theorem uncached (free : ResolutionNote.marked src = false)
    (first : TableReplacement.edit? src sub = some out) (retains : agrees (state src) out) :
    edit? src sub = some out := by simp [edit?,free,unmarked?,first,publish,retains]

theorem uncached_retained (free : ResolutionNote.marked src = false)
    (first : TableReplacement.edit? src sub = some prior) (reject : ¬ agrees (state src) prior)
    (second : Replacement.apply? (fun z l => retaining (((carrierAreas src.size).run.run src).toOption.getD [])
      (PoolUses.query z l)) src sub = some out) (accept : agrees (state src) out) :
    edit? src sub = some out := by simp [edit?,free,unmarked?,first,publish,reject,second,accept]

theorem unmarked_agrees (free : ResolutionNote.marked src = false)
    (done : edit? src sub = some out) : agrees (state src) out := by
  simp only [edit?,free,Bool.false_eq_true,↓reduceIte] at done
  obtain ⟨r,_,rfl⟩ := Option.map_eq_some_iff.mp done
  exact r.property

/-- Original note-selection bytes that the ordinary fixed-pool inverse cannot
    alter. The source qualifier computes permissions, without proposing a file. -/
def frozen (src : ByteArray) (sub : substitution) (l : NeededRead.Layout) : Bool :=
  let framed := {l with frame := (PoolUses.query src.size l).spans src ++ l.frame}
  let write := NeededPool.writableBy framed l.refs (NeededPool.Family.Demand.slot ∘ VersionEdit.demand (VersionEdit.change sub))
    ⟨0,l.pool.len⟩ (Replacement.retained src l sub)
  (noteState src.size).spans src |>.all fun a => (List.range' a.pos a.len).all fun i => !write i

/-- An independently protected original NOTE reading and an ordinary fixed-pool
    resource entail the winning public file, including the requested role change. -/
theorem unmarked_from_source (free : ResolutionNote.marked src = false)
    (original : (ResolutionNote.inspect src).toOption = some v) (route : VersionOwners.Runtime.route src = some l)
    (stable : frozen src sub l) (capacity : Replacement.Source PoolUses.query src sub) :
    ∃ out names aux, edit? src sub = some out ∧ state out = state src ∧ roles src = some names ∧
      roles out = some (names.map fun (r,n) => (r,VersionEdit.change sub r n)) ∧
      subscribers src = some aux ∧ subscribers out = some aux := by
  obtain ⟨out,names,aux,fixed,size,old,new,read,read',_⟩ := Replacement.realizes capacity
  obtain ⟨m,ns,r,seen,available⟩ := capacity
  cases Option.some.inj (r.symm.trans route)
  obtain ⟨file,chosen,sz,frame,_⟩ := NeededPool.Family.from_resources src available (NeededRead.routeWith_bounds route).2.2
  have sameFile : Replacement.edit? src sub = some file := by
    simpa [Replacement.edit?,Replacement.apply?,Replacement.applyWith?,route,seen,Except.toOption] using chosen
  cases Option.some.inj (sameFile.symm.trans fixed)
  have unchanged := (noteState src.size).locality src _ fun a ha => NeededPool.same_window size a fun i lo hi => by
    have site : i ∈ List.range' a.pos a.len := List.mem_range'.mpr ⟨i-a.pos,by dsimp [Area.stop] at hi; omega,by simp; omega⟩
    have h := List.all_eq_true.mp (List.all_eq_true.mp stable a ha) i site
    exact frame i (by simpa using h)
  have notes : state out = state src := by simpa only [state,View.source_size,size] using unchanged
  have yes : agrees (state src) out := by simp [agrees,notes,original]
  exact ⟨out,names,aux,uncached free (TableReplacement.fixed_success fixed) yes,notes,old,new,read,read'⟩

theorem retaining_run (held : List Area) (q : Query α) (v : View) : (retaining held q).run v = q.run v := by
  induction held with
  | nil => rfl
  | cons a rest ih => exact ih

theorem heldSpans (held : List Area) (q : Query α) (v : View) :
    (retaining held q).spans v = held ++ q.spans v := by
  induction held with
  | nil => rfl
  | cons a rest ih => exact congrArg (a :: ·) ih

private theorem runMarked (held : List Area) (z : Nat) (l : NeededRead.Layout) (b : ByteArray) :
    (markedReader held z l).run b = (do
      let n ← (ResolutionNote.reading z).run.run b
      let a ← (PoolUses.query z l).run b
      return (n,a)) := by
  simp only [markedReader,retaining_run,bind,ExceptT.bind,ExceptT.mk,ExceptT.run,pure,ExceptT.pure,Query.run_bind]
  cases hn : Query.run (View.source b) (ResolutionNote.reading z) <;> cases ha : (PoolUses.query z l).run b <;>
    simp [ha,ExceptT.bindCont,Query.run_bind,Except.bind,Except.pure] <;> rfl

/-- Erasure is derived on the original file. Fixed-pool capacity on those
    prospective bytes suffices before any dependency assignment is selected. -/
structure Source (src : ByteArray) (sub : substitution) where
  views : Views
  marked : ResolutionNote.marked src = true
  original : ResolutionNote.inspect src = .ok views
  names : List (NeededRead.Role × ByteArray)
  readNames : roles src = some names
  changes : names.any (fun (r,n) => VersionEdit.change sub r n != n) = true
  aux : PoolUses.Observation
  readAux : subscribers src = some aux
  writes : Writes
  held : List Area
  plan : ResolutionNote.erasure (storage src) src = .ok (writes,held)
  absent : ResolutionNote.inspect (emit src writes) = .ok ⟨none,[]⟩
  retained : roles (emit src writes) = some names ∧ subscribers (emit src writes) = some aux
  onOriginal : ∀ a ∈ held, a.bytes (emit src writes) = a.bytes src
  capacity : Replacement.Source (markedReader held) (emit src writes) sub

theorem from_source (s : Source src sub) : ∃ out, edit? src sub = some out ∧
    ResolutionNote.inspect out = .ok ⟨none,[]⟩ ∧ roles src = some s.names ∧
    roles out = some (s.names.map fun (r,n) => (r,VersionEdit.change sub r n)) ∧
    subscribers src = some s.aux ∧ subscribers out = some s.aux ∧
    ∀ a ∈ s.held, a.bytes out = a.bytes src := by
  let mid := emit src s.writes
  obtain ⟨l,ns,hL,hR,possible⟩ := s.capacity
  obtain ⟨out,applied,size,frame,_,_⟩ := NeededPool.Family.from_layout mid possible (NeededRead.routeWith_bounds hL).2.2
  have fixed : Replacement.apply? (markedReader s.held) mid sub = some out := by
    simpa [Replacement.apply?,Replacement.applyWith?,mid,hL,hR,Except.toOption] using applied
  obtain ⟨_,xs,_,selected,_,before,after,_,_,_⟩ := Replacement.realizes s.capacity
  cases Option.some.inj (selected.symm.trans fixed)
  have kept a (h : a ∈ s.held) := (frame a (List.mem_append_left _ (by
    change a ∈ (retaining s.held _).spans mid
    rw [heldSpans]; exact List.mem_append_left _ h))).trans (s.onOriginal a h)
  have loc := (markedReader s.held mid.size l).locality mid out (fun a h => frame a (List.mem_append_left _ h))
  rw [runMarked,runMarked] at loc
  have zero := s.absent
  change (ResolutionNote.reading mid.size).run.run mid = .ok _ at zero
  have original := s.retained.2
  simp only [subscribers,Replacement.observe,hL,bind,Option.bind] at original
  have base : (PoolUses.query mid.size l).run mid = .ok s.aux := by
    cases k : (PoolUses.query mid.size l).run mid <;> simp_all [Except.toOption,mid]
  rw [zero,base] at loc
  have finalRoot : VersionOwners.Runtime.route out = some l := by
    apply NeededRead.routeWith_stable hL size
    exact fun a m => frame a (List.mem_append_right _ m)
  have split : ResolutionNote.inspect out = .ok ⟨none,[]⟩ ∧ subscribers out = some s.aux := by
    simp only [ResolutionNote.inspect,subscribers,Replacement.observe,finalRoot,size,bind,Option.bind]
    cases hn : (ResolutionNote.reading mid.size).run.run out <;> cases ha : (PoolUses.query mid.size l).run out <;>
      simp_all [bind,Except.bind,pure,Except.pure,Except.toOption]
  have drop : ResolutionNote.eraseWith (storage src) src = .ok (mid,s.held) := by
    simp [ResolutionNote.eraseWith,s.plan,s.absent,mid,bind,Except.bind,pure,Except.pure]
    rfl
  rw [show xs = s.names from Option.some.inj (before.symm.trans s.retained.1)] at after
  refine ⟨out,?_,split.1,s.readNames,after,s.readAux,split.2,kept⟩
  simp [edit?,cached?,s.marked,s.original,s.readNames,s.changes,s.readAux,drop,mid,s.retained,
    show Replacement.apply? _ (emit src s.writes) sub = some out from fixed,split.1,guard,List.all_eq_true,Except.toOption,bind,Option.bind,show
      (some (⟨none,[]⟩ : Views) == some ⟨none,[]⟩) = true by decide]
  rw [ite_eq_left kept]
end ElfTheory.CachedReplacement
