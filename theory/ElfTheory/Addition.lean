import ElfTheory.NoteOccurrence
import ElfTheory.CachedReplacement
import ElfTheory.PathFitting
import ElfTheory.PathOperation
import ElfTheory.LoadMapping
import ElfTheory.TableReplacement
import Std.Data.TreeSet.Basic

namespace ElfTheory.Addition
open Editor Editor.Header Editor.Dynamic

/-- Upstream inserts each requested name once in unsigned-byte lexical order. -/
def ordered (requests : List ByteArray) : List ByteArray :=
  (Std.TreeSet.ofList requests (fun a b => compare a.data b.data)).toList

private def intern (name : ByteArray) : StateT ByteArray Option Nat := fun pool =>
  if clean : 0 ∉ name.data then
    let choice := StringPool.internAt pool 0 name clean
    some (choice.index,choice.bytes)
  else none

/-- Project the requested spellings onto the existing table binding. The new tail
    may be written only where all originally enlisted object and name reads agree. -/
private def stage? (src : ByteArray) (names : List ByteArray) (moved retiring : Bool) : Option (Writes × List Area) := do
  let ⟨l,el⟩ ← (VersionOwners.Runtime.route src).attach
  let ⟨roles,er⟩ ← (VersionOwners.observeWith (some l) (·.name src)).attach
  let base := TableExtent.original l
  let (_,packed) ← (names.mapM intern).run (base.bytes src)
  if packed.size == base.len then return ([],[])
  let i : TableReplacement.Input src := ⟨l,el,roles,by simpa only [VersionOwners.Runtime.observe, VersionOwners.observeAt,el] using er,packed.size⟩
  let p ← i.prepare? moved
  let file := p.fields.materialize src i.length
  let ws := [(p.fields.target.pos+base.len,packed.extract base.len packed.size)]
  let uses := (PoolUses.located [] file.size p.layout).run
  let keep := if retiring then p.layout.frame ++ p.held else
    p.layout.frame ++ (PoolUses.queryWith p.sites file.size p.layout).spans file ++ uses.spans file
  guard (p.fields.target.stop ≤ file.size && preserves file ([base, p.copy] ++ keep) ws)
  return (p.fields.schedule src ++ ws,keep)

/-- A changed singleton path releases only the part of its old spelling which
    no remaining reader or newly selected spelling needs. -/
private def retirement? (src file : ByteArray) (orig : Removal.Original src) (bound : Removal.Original file)
    (name : ByteArray) (winner k idx : Nat) (keep : List Area) : Option Writes := do
  let base := (← VersionOwners.Runtime.route src).pool
  let l ← VersionOwners.Runtime.route file
  let old ← Indirect.spelling (base.bytes src) idx
  if old == name then return []
  let active := l.pool.pos+idx
  let sites := [base.pos+idx,active].eraseDups.map (Area.mk · (old.size+1))
  let siblings ← PathFitting.otherNames? file l (if k == 29 then .runpath else .rpath) idx
  let physical {b : ByteArray} (o : Removal.Original b) : Option (List Area) := do
    return (← Removal.subscribers? b o.root o.rows sites) ++ (← ((ResolutionNote.carrierAreas b.size).run.run b).toOption)
  let uses := (PoolUses.located [] file.size l).run
  let (names,_) ← (uses.run file).toOption
  let assigned := [bound.root.strings,bound.root.linked,l.pool].map (fun a => Area.mk (a.pos+winner) (name.size+1))
  let held := assigned ++ keep ++ l.frame ++ uses.spans file ++ l.refs.map (·.word) ++ siblings ++ (← physical orig) ++ (← physical bound)
  let wires := assigned ++ siblings ++ names.map (fun (pos,n) => Area.mk pos (n.size+1))
  let free := wires.foldl (init := old.size) fun n a =>
    if a.stop == active+old.size+1 then min n (a.pos-active) else n
  return sites.map (fun a => (a.pos,PathFitting.retireBody a.pos held old (if a.pos == active then old.size else free)))

inductive Selection where | needed | soname | rpath | runpath
  deriving DecidableEq

def Selection.isPath (s : Selection) := s == .runpath || s == .rpath

def Selection.tag : Selection → Nat | .needed => 1 | .soname => 14 | .rpath => 15 | .runpath => 29

/-- When a path changes mode its existing operand belongs to the requested sequence. -/
private def retag (old new : Nat) (rows : List Removal.Row) :=
  rows.map fun (k,i) => (if k == old then new else k,i)

def Selection.rows (s : Selection) (rows : List Removal.Row) :=
  match s with | .rpath => retag 29 15 rows | .runpath => retag 15 29 rows | _ => rows

def Selection.read (s : Selection) (o : Removal.Original src anyFormat) :=
  Removal.roleNames s.tag o.tables (s.rows o.rows)

private theorem retag_filter (a b : Nat) (rows : List Removal.Row) (p : Removal.Row → Bool)
    (x : ∀ i, p (a,i) = false) (y : ∀ i, p (b,i) = false) :
    (retag a b rows).filter p = rows.filter p := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    rcases r with ⟨k,i⟩
    by_cases h : k = a <;> simp_all [retag,List.filter_cons]

/-- One occurrence equation interpreted either as byte names or as table indices. -/
def Selection.replace (s : Selection) (new old : List α) :=
  match s with | .needed => new ++ old | _ => old.dropLast ++ new

/-- Compare every elected original reading with the meaning of the assignment. -/
def Selection.fixed? (s : Selection) (o : Removal.Original src anyFormat) (name : ByteArray) := do
  let views ← s.read o
  return views.map (s.replace [name]) == views

theorem Selection.fixed_of (o : Removal.Original src anyFormat) (s : Selection)
    (read : s.read o = some views) (fixed : views.map (s.replace [name]) = views) :
    s.fixed? o name = some true := by simp [fixed?,read,fixed]

private def Selection.dependencies (s : Selection) (requests : List ByteArray) (old : List (List ByteArray)) :=
  match s with | .needed => old.map (ordered requests ++ ·) | _ => old

private theorem values_filter (tag : Nat) (rs : List Removal.Row) :
    NeededRead.values rs tag = (rs.filter (fun r => r.1 == tag)).map Prod.snd := by
  induction rs with
  | nil => rfl
  | cons r rs ih => rcases r with ⟨k,v⟩; by_cases h : k = tag <;> simp_all [NeededRead.values]

private def occupants (tag : Nat) : List Removal.Row → List Nat → List Removal.Row
  | [], is => is.map (tag,·)
  | r :: rs, is =>
    if r.1 == tag then match is with
      | [] => occupants tag rs []
      | i::js => (tag,i) :: occupants tag rs js
    else r :: occupants tag rs is

private theorem projections (tag : Nat) (rs : List Removal.Row) (indices : List Nat) (p : Removal.Row → Bool)
    (other : ∀ i, p (tag,i) = false) :
    NeededRead.values (occupants tag rs indices) tag = indices ∧
    (occupants tag rs indices).filter p = rs.filter p := by
  fun_induction occupants tag rs indices <;> (try cases ‹Removal.Row›) <;>
    simp_all [NeededRead.values,List.filterMap_map,Function.comp_def,List.filter_cons]
  exact ‹_ ∧ _›.1

/-- Existing selected rows and then rows starting at the old stop hold the result. -/
def Selection.word (s : Selection) (o : Removal.Original src) : Nat → Nat :=
  let live := (s.rows o.rows).dropLast
  let slots := (live.zipIdx.filter fun (r,_) => r.1 == s.tag).map Prod.snd
  fun j => o.root.named.file.pos + (2*(slots[j]?.getD (live.length+(j-slots.length)))+1)*o.root.f.width

/-- A retained source index or a requested literal. The file entry requires each
    original selected index to decode in every participating bounded pool. -/
abbrev Goal := Nat ⊕ ByteArray
def meaning (t : ByteArray) (g : Goal) := g.elim (fun i => (Indirect.spelling t i).getD .empty) id
abbrev Assignment (ts : List ByteArray) (gs : List Goal) :=
  {is : List Nat // ∀ t ∈ ts, is.mapM (Indirect.spelling t) = some (gs.map (meaning t))}

/-- Each original offset retains its meaning in each table; each literal changes it.
    The chosen representation carries those readings through the entire sequence. -/
def assign (src : ByteArray) (held : List Area) (f : Format) (word : Nat → Nat) (ts : List ByteArray)
    (j : Nat) (gs : List Goal) (incoming : Nat → List (ByteArray × ByteArray) := fun _ => []) : Option (Assignment ts gs) :=
  match gs with
  | [] => some ⟨[], by simp⟩
  | g :: gs => do
    let ⟨i,hit⟩ ← (resident? src held f (word j) ts (meaning · g) (incoming (word j))).attach
    let ⟨is,rest⟩ ← assign src held f word ts (j+1) gs incoming
    return ⟨i :: is,by
      intro t m; simp [List.mapM_cons,resident_reads hit t m,rest t m]⟩

/-- Source witnesses suffice to obtain indices with their per-table meanings.
    The file entry supplies the row addresses and licenses their joint serialization. -/
theorem assign_from {word : Nat → Nat} {gs : List Goal}
    (h : ∀ x ∈ gs.zipIdx j, (resident? src held f (word x.2) ts (meaning · x.1) (incoming (word x.2))).isSome) :
    (assign src held f word ts j gs incoming).isSome := by
  induction gs generalizing j with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨i,hit⟩ := Option.isSome_iff_exists.mp (h (g,j) (by simp))
    obtain ⟨as,rest⟩ := Option.isSome_iff_exists.mp (ih (j := j+1) fun x hx => h x (by simp [hx]))
    simp [assign,hit,rest,Option.attach]

theorem assign_of_resident {word : Nat → Nat} {gs : List Goal} (h : ∀ x ∈ gs.zipIdx j, ∃ i < (ts.headD .empty).size,
    (∀ t ∈ ts, Indirect.spelling t i = some (meaning t x.1)) ∧ wordFits src held f (word x.2) i) :
    (assign src held f word ts j gs).isSome := assign_from fun x hx => resident_iff.mpr (h x hx)

private theorem wanted_names (s : Selection) (t : ByteArray) (ns : List ByteArray) (old : List Nat)
    (h : old.mapM (Indirect.spelling t) = some os) :
    (s.replace (ns.map Sum.inr) (old.map Sum.inl)).map (meaning t) = s.replace ns os := by
  have m := Removal.mapM_image (g := fun i => some ((Indirect.spelling t i).getD .empty)) (op := id) h
    (fun i _ v eq => by simp [eq])
  have oldRead : old.map (fun i => (Indirect.spelling t i).getD .empty) = os := by
    simp only [←Option.pure_def,List.mapM_pure,List.map_id] at m
    exact Option.some.inj m
  cases s <;> simp [Selection.replace,meaning,List.map_map,Function.comp_def,List.map_dropLast,oldRead]

/-- A path session retains each SONAME view and leaves only its requested mode active. -/
def Selection.pathFrame (s : Selection) (orig : Removal.Original src) (ts : List ByteArray) (rs : List Removal.Row) : Bool :=
  let check := fun other => (NeededRead.values rs other).isEmpty &&
    (Removal.roleNames 14 orig.tables orig.rows).isSome &&
    Removal.roleNames 14 ts rs == Removal.roleNames 14 orig.tables orig.rows
  match s with | .rpath => check 29 | .runpath => check 15 | _ => true

/-- Source reads, new spellings and the stopped row encoding, before publication. -/
structure Input (src : ByteArray) (requests : List ByteArray) (which := Selection.needed) where
  original : Removal.Original src
  startup : (Removal.protected? src original.root original.rows original.rows (!which.isPath)).isSome
  before : List (List ByteArray)
  readBefore : which.read original = some before
  stage : Writes
  bound : Removal.Original (emit src stage)
  sized : (emit src stage).size = src.size
  sameRoot : bound.root.named.file = original.root.named.file ∧ bound.root.runtime.va = original.root.runtime.va
  mapping : LoadMapping.agrees original.root.programs bound.root.programs
  raw : ByteArray
  after : List Removal.Row
  encoded : DynamicRows.scan bound.root.f raw = .ok after
  samePools : Removal.key after = Removal.key bound.rows
  selected : Removal.roleNames which.tag bound.tables after = some (before.map (which.replace (ordered requests)))
  named : Removal.names bound.tables after = some (which.dependencies requests original.lines)
  pathFrame : which.pathFrame original bound.tables after

/-- Ways to supply a requested spelling before assigning the DYNAMIC operands. -/
inductive Binding where | inPlace | relocated | fitting
  deriving DecidableEq

def input? (src : ByteArray) (requests : List ByteArray) (how : Binding) (which := Selection.needed)
    (initial : Option Removal.NameFields := none) :
    Option (Input src requests which) := do
  let opposite := match which with | .runpath => some 15 | .rpath => some 29 | _ => none
  guard (how != .fitting || opposite.isSome)
  let orig ← Removal.original? src
  let tag := which.tag
  let ⟨before,known⟩ ← (which.read orig).attach
  let ns := ordered requests
  let ⟨held,startup⟩ ← (Removal.protected? src orig.root orig.rows orig.rows (!which.isPath)).attach
  let goals := fun rows => which.replace (ns.map Sum.inr) ((NeededRead.values (which.rows rows) tag).map Sum.inl)
  let here := if which == .needed then orig.nameFields else []
  let fields := initial.getD here
  let solve := fun {file : ByteArray} (o : Removal.Original file) final =>
    assign src held o.root.f (which.word o) o.tables 0 (goals o.rows) (Removal.incoming fields final)
  let Grant := ((ws : Writes) × (o : Removal.Original (emit src ws)) × Assignment o.tables (goals o.rows))
  let binding : Writes → Option Grant := fun ws => do
    let o ← Removal.original? (emit src ws)
    return ⟨ws,o,← solve o (if fields.isEmpty then [] else o.nameFields)⟩
  let granted : Option Grant := match how with
    | .fitting => do
      let [n] := ns | none
      let slot ← PathFitting.acquire? src orig (← opposite) n
      binding slot.writes
    | _ => do
      let oldPath := if which.isPath then match orig.rows.filter (fun r => r.1 == 15 || r.1 == 29) with
        | [r] => some r | _ => none else none
      let direct := solve orig here
      let pair : Option (Grant × List Area) := (direct.map (fun is => (⟨[],orig,is⟩,[]))) <|> do
        let (ws,keep) ← stage? src ns (how == .relocated) oldPath.isSome
        return (← binding ws,keep)
      let (g,keep) ← pair
      let clean : Option Grant := do
        let some (k,idx) := oldPath | return g
        let [name] := ns | return g
        let [winner] := g.2.2.val | return g
        if direct.isSome && how == .relocated then return g
        let edits ← retirement? src _ orig g.2.1 name winner k idx keep
        if edits.isEmpty then return g
        let total := g.1 ++ edits
        let fresh ← Removal.original? (emit src total)
        let indices := g.2.2.val
        if h : ∀ t ∈ fresh.tables, indices.mapM (Indirect.spelling t) = some ((goals fresh.rows).map (meaning t)) then
          return ⟨total,fresh,⟨indices,h⟩⟩
        else none
      clean <|> (if direct.isSome then some g else none)
  let ⟨stage,o,indices,answers⟩ ← granted
  let file := emit src stage
  if source : file.size = src.size ∧ o.root.named.file = orig.root.named.file ∧
      o.root.runtime.va = orig.root.runtime.va ∧ o.lines = orig.lines ∧
      LoadMapping.agrees orig.root.programs o.root.programs then
    let ⟨current,prior⟩ ← (which.read o).attach
    let visible := fun xs : List (List ByteArray) => if which.isPath then xs.map (which.replace ns) else xs
    if agreement : visible current = visible before then
      let old := which.rows o.rows.dropLast
      let live := occupants tag old indices
      let f := o.root.f
      let table := o.root.named.file.bytes file
      let (_,term) ← (Named.cellAt f table live.length).toOption
      let after : List Removal.Row := live ++ [(0,term)]
      if room : (∀ r ∈ live, r.1 ≠ 0) ∧ live.length < table.size / (2*f.width) ∧
          ∀ r ∈ after, r.1 < 256^f.width ∧ r.2 < 256^f.width then
        have encoded := (DynamicRows.write_reads f table live term room.1 room.2.1 room.2.2).2
        have declared (p : Removal.Row → Bool) (apart : ∀ i, p (tag,i) = false) (null : ∀ i, p (0,i) = false) :
            after.filter p = (which.rows o.rows).filter p := by
          obtain ⟨all,z,shape,_,_,_⟩ := scanned o.scan
          have kept := (projections tag old indices p apart).2
          cases which <;> simpa [after,live,old,shape,null,Selection.rows,retag] using kept
        have retains (k : Nat) (apart : tag ≠ k) (hz : 0 ≠ k) (hr : 15 ≠ k) (hu : 29 ≠ k) :
            NeededRead.values after k = NeededRead.values o.rows k := by
          have kept := declared (fun r => r.1 == k) (by simp [apart]) (by simp [hz])
          rw [values_filter,kept,values_filter]
          cases which <;> first | rfl | exact congrArg (List.map Prod.snd) (retag_filter _ _ _ _ (by simp [hr,hu]) (by simp [hr,hu]))
        have keys : Removal.key after = Removal.key o.rows :=
          by apply Prod.ext <;> apply retains <;> cases which <;> decide
        have selected : Removal.roleNames tag o.tables after = some (before.map (which.replace (ordered requests))) := by
          have val := (projections tag old indices (fun _ => false) (by simp)).1
          have ix : NeededRead.values after tag = indices := by
            cases which <;> simpa [after,NeededRead.values,List.filterMap_append,live,tag,Selection.tag] using val
          unfold Removal.roleNames; rw [ix]
          have result := Removal.mapM_image (show Removal.roleNames tag o.tables (which.rows o.rows) = some current from prior) fun t m os found =>
            (answers t m).trans (congrArg some (wanted_names which t ns _ found))
          by_cases projected : which.isPath <;> simp_all [visible,ns]
        have needed : Removal.names o.tables after = some (which.dependencies requests orig.lines) := by
          cases which with
          | needed =>
            have eq := Option.some.inj (orig.nameRead.symm.trans known)
            rw [←eq] at selected
            exact selected
          | soname | rpath | runpath =>
            change Removal.roleNames 1 o.tables after = some orig.lines
            have one : NeededRead.values after 1 = NeededRead.values o.rows 1 := by apply retains <;> decide
            unfold Removal.roleNames; rw [one,←source.2.2.2.1]
            exact o.nameRead
        if frame : which.pathFrame orig o.tables after then
          return ⟨orig,Option.isSome_of_eq_some startup,before,known,stage,o,source.1,⟨source.2.1,source.2.2.1⟩,source.2.2.2.2,_,after,encoded,
            keys,selected,needed,frame⟩
        else none
      else none
    else none
  else none

def Input.writes (i : Input src ns which) := i.stage ++ [(i.bound.root.named.file.pos,i.raw)]

/-- The row transform retains the original path NOTE observations. -/
def enrolled? (o : Removal.Original src) (after : List Removal.Row) (ws : Writes) (dynamic := false) (path := dynamic) (legacyNotes := true) := do
  if path then guard (ResolutionNote.state (View.schedule src ws) = ResolutionNote.state src)
  let targets := (ws.map fun (w : Nat × ByteArray) => Area.mk w.1 w.2.size) ++ (if dynamic then [o.root.named.file] else [])
  let seen ← Removal.subscribers? src o.root o.rows targets
  let _ ← Removal.licensesStartup? src o.root o.rows after seen (legacyNotes && !path)
  return seen

/-- The original trace is sufficient even when the executable accepts more assignments. -/
theorem enrolled_of_trace (o : Removal.Original src) (after : List Removal.Row) (ws : Writes)
    (size : (emit src ws).size = src.size) (bounds : ∀ a ∈ (ResolutionNote.noteState src.size).spans src, a.stop ≤ src.size)
    (frame : preserves src ((ResolutionNote.noteState src.size).spans src) ws)
    (other : enrolled? o after ws dynamic false false = some seen) :
    enrolled? o after ws dynamic true = some seen := by
  have same := (ResolutionNote.noteState src.size).locality src (emit src ws) fun a ha =>
    OldStorage.emit_keeps src ws _ a frame ha (bounds a ha)
  have agree : ResolutionNote.state (View.schedule src ws) = ResolutionNote.state src := by
    simpa only [View.schedule_eq,ResolutionNote.state,View.source_size,size] using same
  simpa [enrolled?,agree,guard] using other

abbrev Input.protection? (i : Input src ns which) := enrolled? i.original i.after i.writes false which.isPath

structure Plan (src : ByteArray) (requests : List ByteArray) (which := Selection.needed) where
  input : Input src requests which
  rows : Removal.FilePlan (emit src input.stage) (!which.isPath)
  located : rows.input = input.bound
  encoded : rows.raw = input.raw
  resultRows : rows.after = input.after
  lines : rows.lines = which.dependencies requests input.original.lines
  spans : List Area
  originalSpans : input.protection? = some spans
  frame : (∀ a ∈ spans, a.stop ≤ src.size) ∧ preserves src spans input.writes

private theorem Plan.keeps (p : Plan src ns which) (a : Area) (ha : a ∈ p.spans) :
    a.bytes p.rows.output = a.bytes src := by
  have equal := OldStorage.emit_keeps src p.input.writes p.spans a p.frame.2 ha (p.frame.1 a ha)
  simpa only [Input.writes,emit,List.foldl_append,Removal.FilePlan.output,p.located,p.encoded] using equal

private def qualify? (i : Input src ns which) : Option (Plan src ns which) := do
  let ⟨spans,found⟩ ← i.protection?.attach
  if frame : (∀ a ∈ spans, a.stop ≤ src.size) ∧ preserves src spans i.writes then
    let ⟨p,input,after,lines,raw⟩ ← i.bound.place? i.after i.raw i.encoded _ i.samePools i.named (!which.isPath)
    return ⟨i,p,input,raw,after,lines,spans,found,frame⟩
  else none

def prepare? (src : ByteArray) (requests : List ByteArray) (which := Selection.needed) (initial : Option Removal.NameFields := none) :=
  [.fitting,.inPlace,.relocated].findSome? fun how => (input? src requests how which initial).bind qualify?

def answers? (o : Removal.Original src) (p : Plan mid ns) : Bool :=
  o.accepts Removal.associations p.rows && o.accepts Removal.versionRequirements p.rows

theorem answers_read (o : Removal.Original src) (p : Plan mid ns) (valid : answers? o p) :
    Removal.symbolAssociations? p.rows.output = Removal.symbolAssociations? src ∧
    Removal.runtimeVersions? p.rows.output = Removal.runtimeVersions? src := by
  simp only [answers?,Bool.and_eq_true] at valid
  exact ⟨o.accepts_reads _ p.rows valid.1,o.accepts_reads _ p.rows valid.2⟩

/-- Qualify the same proposed publication against the input to the whole operation. -/
def checkedPlan? (mid : ByteArray) (ns : List ByteArray) (source : Plan mid ns → Removal.Original src)
    (skip := false) (initial : Option Removal.NameFields := none) :=
  (prepare? mid ns .needed initial).filter fun p => skip || answers? (source p) p

def add? (src : ByteArray) (requests : List ByteArray) :=
  (checkedPlan? src requests (·.input.original) requests.isEmpty).map (·.rows.output)

theorem Plan.answers_of_source (p : Plan mid ns) (o : Removal.Original src) (ws : Writes)
    (writes : emit src ws = p.rows.output)
    (assoc : o.supplies Removal.associations p.rows ws)
    (ver : o.supplies Removal.versionRequirements p.rows ws) : answers? o p := by
  simp only [answers?,Bool.and_eq_true]
  exact ⟨o.accepts_of_source _ _ _ writes assoc,o.accepts_of_source _ _ _ writes ver⟩

/-- Original qualifying resources: one table binding and encoded row sequence, old
    subscribers through the complete writes, and a licensed fixed-size row publication. -/
def Source (src : ByteArray) (requests : List ByteArray) (which := Selection.needed) (initial : Option Removal.NameFields := none) : Prop :=
  ∃ (how : Binding) (i : Input src requests which) (spans extra : List Area), input? src requests how which initial = some i ∧
    i.protection? = some spans ∧ ((∀ a ∈ spans, a.stop ≤ src.size) ∧ preserves src spans i.writes) ∧
    i.bound.support? i.after i.raw (!which.isPath) = some extra ∧ Removal.licensed i.bound i.raw extra

theorem feasible (h : Source src requests which initial) : (prepare? src requests which initial).isSome := by
  obtain ⟨m,i,spans,extra,bound,found,framed,support,room⟩ := h
  apply List.findSome?_isSome_iff.mpr
  exact ⟨m,by cases m <;> simp,by
      simp [bound,qualify?,found,framed.2,Removal.Original.place?,support,room,Option.attach]
      exact framed.1⟩

theorem from_source (h : Source src requests)
    (readers : ∀ p : Plan src requests, prepare? src requests = some p → requests.isEmpty = false →
      p.input.original.supplies Removal.associations p.rows p.input.writes ∧
      p.input.original.supplies Removal.versionRequirements p.rows p.input.writes) : ∃ (p : Plan src requests) (out : ByteArray),
    prepare? src requests = some p ∧ add? src requests = some out ∧ out.size = src.size ∧
    Removal.observe src = some (p.input.original.rows,p.input.original.lines) ∧
    Removal.observe out = some (p.rows.after,p.input.original.lines.map (ordered requests ++ ·)) ∧
    (Removal.roots out.size).run.run out = .ok p.input.bound.root ∧
    ∀ a ∈ p.spans, a.bytes out = a.bytes src := by
  obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp (feasible h)
  refine ⟨p,?_⟩
  have effect := p.rows.realizes
  have granted : requests.isEmpty || answers? p.input.original p := by
    cases empty : requests.isEmpty with
    | true => rfl
    | false =>
      obtain ⟨sym,ver⟩ := readers p hp empty
      exact p.answers_of_source _ _ (by simp only [Input.writes,emit,List.foldl_append,Removal.FilePlan.output,p.located,p.encoded]) sym ver
  have checked : checkedPlan? src requests (·.input.original) requests.isEmpty = some p := Option.filter_eq_some_iff.mpr ⟨hp,granted⟩
  refine ⟨_,hp,by simp [add?,checked],effect.1.trans p.input.sized,p.input.original.observed,?_,?_,?_⟩
  · exact effect.2.2.1.trans (congrArg (fun ls => some (p.rows.after,ls)) p.lines)
  · rw [effect.1]
    have same := (Removal.roots (emit src p.input.stage).size).run.locality _ p.rows.output fun a m =>
      effect.2.2.2 a (List.mem_append_left _ (List.mem_append_left _ m))
    rw [same,p.rows.input.directory,p.located]
  · exact p.keeps

/-- All SONAME occurrences through the named, linked and mapped pool, in order. -/
def soname (src : ByteArray) := do
  let o ← Removal.original? src
  Removal.roleNames 14 o.tables o.rows

def changesSoname? (src name : ByteArray) : Option Bool := do
  let _ ← (Editor.Header.check src).toOption
  if (← ((format src).read src 16 2).toOption) != 3 then return false
  let o ← Removal.original? src (!editFormat src)
  let same ← Selection.soname.fixed? o name
  guard (same || editFormat src)
  return !same

def setSoname? (src name : ByteArray) : Option ByteArray := do
  if ← changesSoname? src name then
    return (← prepare? src [name] .soname).rows.output
  return src

theorem soname_unchanged (same : changesSoname? src name = some false) :
    setSoname? src name = some src := by simp [setSoname?,same]

theorem soname_fixed (o : Removal.Original src (!editFormat src)) (header : check src = .ok ())
    (shared : (format src).read src 16 2 = .ok 3) (read : Selection.soname.read o = some views)
    (fixed : views.map (Selection.soname.replace [name]) = views) : setSoname? src name = some src := by
  apply soname_unchanged
  simp [changesSoname?,header,shared,Except.toOption,guard,o.selected,Selection.soname.fixed_of o read fixed]

theorem soname_from_source (changed : changesSoname? src name = some true) (capacity : Source src [name] .soname) :
    ∃ (p : Plan src [name] .soname) (out : ByteArray), prepare? src [name] .soname = some p ∧
      setSoname? src name = some out ∧ out.size = src.size ∧
      soname src = some p.input.before ∧ soname out = some (p.input.before.map (fun xs => xs.dropLast ++ [name])) ∧
      Removal.observe src = some (p.input.original.rows,p.input.original.lines) ∧
      Removal.observe out = some (p.rows.after,p.input.original.lines) ∧
      ∀ a ∈ p.spans, a.bytes out = a.bytes src := by
  obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp (feasible capacity)
  obtain ⟨sz,⟨fresh,_,rows,tables,lines⟩,_⟩ := p.rows.capture
  refine ⟨p,_,hp,by simp [setSoname?,changed,hp],sz.trans p.input.sized,?_,?_,p.input.original.observed,?_,?_⟩
  · simpa [soname,p.input.original.selected,Selection.read,Selection.rows,Selection.tag] using p.input.readBefore
  · have law := p.input.selected
    rw [show Selection.soname.replace (ordered [name]) = fun xs : List ByteArray => xs.dropLast ++ [name] from rfl] at law
    simpa [soname,fresh.selected,rows,tables,p.located,p.resultRows,Selection.tag] using law
  · simpa only [rows,lines,p.lines,Selection.dependencies] using fresh.observed
  · exact p.keeps

def pathSelection : Bool → Selection | true => .rpath | false => .runpath

/-- Source-side effective path for ADD. Each of the three original readers must agree. -/
def agreedPath? (src : ByteArray) : Option ByteArray := do
  let o ← Removal.original? src
  return (← PathOperation.effective? o).2

/-- Conversion precedes spelling equality. Empty on an originally pathless file
    preserves absence. Mixed modes and multiple opposite tags need a different election. -/
inductive PathAction (src : ByteArray) where
  | ordinary (changed : Bool) (absent : changed → (ResolutionNote.state src).1 = some ⟨none,[]⟩)
  | keepNote | clear | invalidate | mode (output : ByteArray)
  deriving DecidableEq

def pathAction? (src name : ByteArray) (force : Bool) : Option (PathAction src) := do
  let o ← Removal.original? src (!editFormat src)
  let s := pathSelection force
  let here := NeededRead.values o.rows s.tag
  let other := NeededRead.values o.rows (pathSelection (!force)).tag
  unless other.isEmpty || (here.isEmpty && other.length == 1) do
    let (changed,rows) ← PathOperation.modeRows? o name s.tag
    unless changed do return .ordinary false (by simp)
    if h : (!editFormat src) = false then return .mode (← PathOperation.modeFile? (h ▸ o) rows).output else none
  if other.isEmpty && !here.isEmpty then
    if ← s.fixed? o name then return .ordinary false (by simp)
  guard (editFormat src)
  let ⟨cache,read⟩ ← (ResolutionNote.inspect src).toOption.attach
  if here.isEmpty && other.isEmpty && name.isEmpty then
    return if cache = ⟨none,[]⟩ then .ordinary false (by simp) else .clear
  if free : cache = ⟨none,[]⟩ then
    return .ordinary true (fun _ => (ResolutionNote.state_fst _).trans (read.trans (congrArg some free)))
  if ← s.fixed? o name then
    guard (!other.isEmpty && (ResolutionNote.state src).2.isSome)
    return .keepNote
  guard ((!here.isEmpty || !other.isEmpty) && (← agreedPath? src) != name)
  return .invalidate

def changesPath? (src name : ByteArray) (force : Bool) : Option Bool :=
  match pathAction? src name force with | some (.ordinary b _) => some b | _ => none

private theorem action_of_changes (h : changesPath? src name force = some b) :
    ∃ free, pathAction? src name force = some (.ordinary b free) := by
  cases act : pathAction? src name force with
  | none => simp [changesPath?,act] at h
  | some a => cases a <;> simp_all [changesPath?]

/-- File-level path guarantees shared by word assignment and retaining the original index. -/
def SlotReads (src out name : ByteArray) (force path : Bool) : Prop :=
  ∃ (o : Removal.Original src) (f : Removal.Original out), ∃ before ws dynamic spans,
    (pathSelection force).read o = some before ∧
    Removal.roleNames (pathSelection force).tag f.tables f.rows = some (before.map (fun ns => ns.dropLast ++ [name])) ∧
    (pathSelection force).pathFrame o f.tables f.rows ∧ f.lines = o.lines ∧
    f.root.named.file = o.root.named.file ∧ f.root.runtime.va = o.root.runtime.va ∧
    LoadMapping.agrees o.root.programs f.root.programs ∧ out.size = src.size ∧
    out = emit src ws ∧ enrolled? o f.rows ws dynamic path path = some spans ∧ ∀ a ∈ spans, a.bytes out = a.bytes src

abbrev PathReads (src out name : ByteArray) (force : Bool) :=
  SlotReads src out name force true ∧ (ResolutionNote.state src).1 = some ⟨none,[]⟩

theorem SlotReads.notes (h : SlotReads src out name force true) :
    ResolutionNote.state out = ResolutionNote.state src := by
  obtain ⟨o,f,b,ws,d,sp,_,_,_,_,_,_,_,_,rfl,found,_⟩ := h
  by_cases ok : ResolutionNote.state (View.schedule src ws) = ResolutionNote.state src
  · simpa only [View.schedule_eq] using ok
  · simp [enrolled?,ok,guard] at found
    cases found

theorem PathReads.notes (h : PathReads src out name force) :
    ResolutionNote.state out = (some ⟨none,[]⟩,(ResolutionNote.state src).2) := by rw [h.1.notes,←h.2]

theorem PathReads.cache (h : PathReads src out name force) : ResolutionNote.inspect out = .ok ⟨none,[]⟩ := by
  have view := congrArg Prod.fst h.notes
  rw [ResolutionNote.state_fst] at view
  cases eq : ResolutionNote.inspect out <;> simp_all [Except.toOption]

theorem Plan.pathReads (p : Plan src [name] (pathSelection force)) : SlotReads src p.rows.output name force true := by
  obtain ⟨sz,⟨f,root,rows,tables,lines⟩,_⟩ := p.rows.capture
  have sel := p.input.selected
  rw [show (pathSelection force).replace (ordered [name]) = fun xs : List ByteArray => xs.dropLast ++ [name] by cases force <;> rfl] at sel
  have emitted : p.rows.output = emit src p.input.writes := by
    simp only [Input.writes,emit,List.foldl_append,Removal.FilePlan.output,p.located,p.encoded]
  refine ⟨p.input.original,f,p.input.before,p.input.writes,false,p.spans,p.input.readBefore,?_⟩
  rw [root,rows,tables,lines,p.located,p.resultRows]
  cases force <;> exact ⟨sel,p.input.pathFrame,p.lines,p.input.sameRoot.1,p.input.sameRoot.2,p.input.mapping,
    sz.trans p.input.sized,emitted,p.originalSpans,p.keeps⟩

private def reads (o : Removal.Original src) (spans : List Area) :=
  o.root.named.file :: (Removal.roots src.size).run.spans src ++ spans

/-- All checks operate on the original row list, source reads and one projected pool.
    The three roots elect that pool independently. -/
abbrev Ready (force : Bool) (o : Removal.Original src) (s : PathFitting.Slot src name) (spans : List Area) :=
  let rows := o.rows
  let v := View.schedule src s.writes
  let ts := List.replicate 3 (v.area s.pool)
  (∀ a ∈ reads o spans, a.stop ≤ src.size) ∧ preserves src (reads o spans) s.writes ∧ v.size = src.size ∧
    ((Removal.pools o.root (Removal.key rows)).run.run v).toOption = some ts ∧
    Removal.names ts rows = some o.lines ∧ NeededRead.values rows (pathSelection force).tag = [s.index] ∧
    (pathSelection force).read o = some [[s.old],[s.old],[s.old]] ∧ (pathSelection force).pathFrame o ts rows

theorem realizesReady {o : Removal.Original src} {s : PathFitting.Slot src name} (paid : Ready force o s spans) (seen : enrolled? o o.rows s.writes true path path = some spans) :
    SlotReads src (emit src s.writes) name force path ∧ Removal.observe (emit src s.writes) = Removal.observe src := by
  let file := emit src s.writes
  let ts := List.replicate 3 (s.pool.bytes file)
  obtain ⟨room,frame,size,q,names,idx,old,others⟩ := paid
  simp only [View.schedule_eq] at size q names others
  have kept (a) (h : a ∈ reads o spans) := OldStorage.emit_keeps src s.writes _ a frame h (room a h)
  have d := (Removal.roots src.size).run.locality src file fun a h => kept a (by simp [reads,h])
  have scan : DynamicRows.scan o.root.f (o.root.named.file.bytes file) = .ok o.rows := by
    rw [kept o.root.named.file (by simp [reads])]; exact o.scan
  have pools : (Removal.pools o.root (Removal.key o.rows)).run.run file = .ok ts := by
    cases h : (Removal.pools o.root (Removal.key o.rows)).run.run file <;> simp_all [Except.toOption,file,ts]
  let f : Removal.Original file := ⟨o.root,o.rows,ts,o.lines,by rw [show file.size = src.size from size,d]; exact o.directory,scan,pools,names⟩
  refine ⟨⟨o,f,[[s.old],[s.old],[s.old]],s.writes,true,spans,old,?_,others,rfl,rfl,rfl,?_,size,rfl,seen,?_⟩,f.observed.trans o.observed.symm⟩
  · simp [f,Removal.roleNames,idx,ts,file,s.bounded]
  · simp [f,LoadMapping.agrees,List.all_eq_true]
  · exact fun a h => kept a (by simp [reads,h])

def SlotSource (force path : Bool) (s : PathFitting.Slot src name) : Prop :=
  ∃ (o : Removal.Original src), ∃ spans, PathFitting.acquire? src o (pathSelection force).tag name = some s ∧
    enrolled? o o.rows s.writes true path path = some spans ∧ Ready force o s spans

abbrev FittingSource (force : Bool) (s : PathFitting.Slot src name) := SlotSource force true s

def direct? (src name : ByteArray) (force : Bool) : Option {s : PathFitting.Slot src name // FittingSource force s} := do
  let o ← Removal.original? src
  let ⟨s,acquire⟩ ← (PathFitting.acquire? src o (pathSelection force).tag name).attach
  let ⟨spans,seen⟩ ← (enrolled? o o.rows s.writes true).attach
  if paid : Ready force o s spans then return ⟨s,o,spans,acquire,seen,paid⟩ else none

/-- The first certified fitting or prepared assignment, including the coordinates
    needed by subscribers elected before a preceding edit. -/
def pathSchedule? (src name : ByteArray) (force : Bool)
    (slot : Option {s : PathFitting.Slot src name // FittingSource force s}) :
    Option {ws : Writes // SlotReads src (emit src ws) name force true} :=
  slot.map (fun s => ⟨s.val.writes, by
    obtain ⟨_,_,_,seen,paid⟩ := s.property; exact (realizesReady paid seen).1⟩) <|>
    (prepare? src [name] (pathSelection force)).map fun p => ⟨p.input.writes,by
      simpa only [Input.writes,emit,List.foldl_append,Removal.FilePlan.output,p.located,p.encoded] using p.pathReads⟩

theorem schedule_fitting {s : PathFitting.Slot src name} (capacity : FittingSource force s) :
    ∃ reads, pathSchedule? src name force (direct? src name force) = some ⟨s.writes,reads⟩ := by
  obtain ⟨o,spans,slot,seen,paid⟩ := capacity
  refine ⟨(realizesReady paid seen).1,?_⟩
  simp [pathSchedule?,direct?,o.selected,slot,seen,Option.attach]
  exact Or.inl paid

def writePath? (src name : ByteArray) (force : Bool)
    (slot : Option {s : PathFitting.Slot src name // FittingSource force s}) :
    Option {out // SlotReads src out name force true} :=
  (pathSchedule? src name force slot).map fun s => ⟨emit src s.val,s.property⟩

export CacheEdit (targets RetainedSchedule invalidateWith? invalidateWith_notes)

def invalidated? (src name : ByteArray) (force : Bool) :=
  invalidateWith? src (fun mid => (pathSchedule? mid name force (direct? mid name force)).map
    fun ws => ⟨ws.val,ws.property.notes⟩) (fun b => (ResolutionNote.prefixErasure (CachedReplacement.storage b) b).toOption)

def dependencySchedule? (o : Removal.Original src) (mid : ByteArray) (ns : List ByteArray) : Option (RetainedSchedule mid) := do
  let p ← checkedPlan? mid ns (fun _ => o) (initial := some o.nameFields)
  let ws := p.input.writes
  CacheEdit.retained? mid ws

def addWithCache? (src : ByteArray) (ns : List ByteArray) :=
  if ns.isEmpty || (ResolutionNote.inspect src).toOption.all (fun v => v.named.isNone && v.runtime.isEmpty) then
    add? src ns
  else do
    let o ← Removal.original? src
    CacheEdit.invalidateAt? o (dependencySchedule? o · ns) (CacheEdit.residualFor? o true)

/-- Every successful marked ADD keeps the original version and syminfo answers
on the bytes which the ordinary command publishes. -/
theorem marked_answers (active : ns.isEmpty = false)
    (marked : (ResolutionNote.inspect src).toOption.all (fun v => v.named.isNone && v.runtime.isEmpty) = false)
    (success : addWithCache? src ns = some out) :
    Removal.symbolAssociations? out = Removal.symbolAssociations? src ∧
      Removal.runtimeVersions? out = Removal.runtimeVersions? src := by
  have route : (Removal.original? src).bind (fun o =>
      CacheEdit.invalidateAt? o (dependencySchedule? o · ns) (CacheEdit.residualFor? o true)) = some out := by
    simpa [addWithCache?,active,marked] using success
  obtain ⟨o,_,joined⟩ := Option.bind_eq_some_iff.mp route
  unfold CacheEdit.invalidateAt? at joined
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at joined
  obtain ⟨⟨erase,_⟩,_,⟨_,_,⟨_,_,⟨_,_,⟨_,_,⟨w,sched,⟨_,_,⟨_,_,published⟩⟩⟩⟩⟩⟩⟩⟩ := joined
  unfold dependencySchedule? at sched
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at sched
  obtain ⟨p,selected,kept⟩ := sched
  have allowed : answers? o p := (Option.filter_eq_some_iff.mp selected).2
  have wire : w.val = p.input.writes := by
    unfold CacheEdit.retained? at kept
    split at kept
    · exact (congrArg Subtype.val (Option.some.inj kept)).symm
    · exact False.elim (Option.some_ne_none _ kept.symm)
  have actual : emit src (erase ++ w.val) = out := Option.some.inj published
  have combined : emit src (erase ++ p.input.writes) = p.rows.output := by
    simp only [Input.writes,emit,List.foldl_append,Removal.FilePlan.output,p.located,p.encoded]
  rw [← actual,wire,combined]
  exact answers_read o p allowed

/-- Both publication routes preserve the original answers for every active ADD. -/
theorem add_answers (active : ns.isEmpty = false) (success : addWithCache? src ns = some out) :
    Removal.symbolAssociations? out = Removal.symbolAssociations? src ∧
      Removal.runtimeVersions? out = Removal.runtimeVersions? src := by
  cases clear : (ResolutionNote.inspect src).toOption.all (fun v => v.named.isNone && v.runtime.isEmpty) with
  | false => exact marked_answers active clear success
  | true =>
    have published : add? src ns = some out := by simpa [addWithCache?,active,clear] using success
    obtain ⟨p,chosen,rfl⟩ := Option.map_eq_some_iff.mp published
    exact answers_read p.input.original p (by simpa [active] using (Option.filter_eq_some_iff.mp chosen).2)

def setPath? (src name : ByteArray) (force := false) : Option ByteArray := do
  match ← pathAction? src name force with
  | .ordinary false _ => return src
  | .mode output => return output
  | .clear => CachedReplacement.removePaths? src
  | .invalidate => invalidated? src name force
  | .keepNote => (writePath? src name force none).map Subtype.val
  | .ordinary true _ => (writePath? src name force (direct? src name force)).map Subtype.val

theorem writePath_from (capacity : Source src [name] (pathSelection force)) :
    (writePath? src name force slot).isSome := by simp [writePath?,pathSchedule?,feasible capacity]

theorem path_unchanged (same : changesPath? src name force = some false) :
    setPath? src name force = some src := by
  obtain ⟨_,act⟩ := action_of_changes same
  simp [setPath?,act]

theorem path_fixed (o : Removal.Original src (!editFormat src))
    (here : NeededRead.values o.rows (pathSelection force).tag ≠ [])
    (mode : NeededRead.values o.rows (pathSelection (!force)).tag = [])
    (read : (pathSelection force).read o = some views)
    (fixed : views.map ((pathSelection force).replace [name]) = views) : setPath? src name force = some src := by
  apply path_unchanged
  simp [changesPath?,pathAction?,guard,o.selected,here,mode,(pathSelection force).fixed_of o read fixed]

def pathNames (src : ByteArray) (force : Bool) := do
  let o ← Removal.original? src
  Removal.roleNames (pathSelection force).tag o.tables o.rows

abbrev PathEffect (src name : ByteArray) (force : Bool) :=
  ∃ out, setPath? src name force = some out ∧ PathReads src out name force

theorem path_fitting_from_source {s : PathFitting.Slot src name} (changed : changesPath? src name force = some true)
    (capacity : FittingSource force s) :
    setPath? src name force = some (emit src s.writes) ∧ PathEffect src name force ∧
      Removal.observe (emit src s.writes) = Removal.observe src := by
  obtain ⟨o,spans,acquire,seen,paid⟩ := capacity
  have h := realizesReady paid seen
  obtain ⟨free,act⟩ := action_of_changes changed
  have out : setPath? src name force = some (emit src s.writes) := by
    obtain ⟨_,picked⟩ := schedule_fitting (s := s) (force := force) ⟨o,spans,acquire,seen,paid⟩
    simp [setPath?,act,writePath?,picked]
  exact ⟨out,⟨_,out,h.1,free rfl⟩,h.2⟩

theorem path_from_source (changed : changesPath? src name force = some true)
    (capacity : Source src [name] (pathSelection force)) : PathEffect src name force := by
  obtain ⟨out,built⟩ := Option.isSome_iff_exists.mp (writePath_from (slot := direct? src name force) capacity)
  obtain ⟨free,act⟩ := action_of_changes changed
  exact ⟨out,by simp [setPath?,act,built],out.property,free rfl⟩

/-- Resources on the author's original file and on its prescribed erase projection.
    The final role, note and subscriber observations follow without inspecting the published file. -/
theorem invalidate_fitting {src name : ByteArray} (o : Removal.Original src)
    (gate : pathAction? src name force = some .invalidate)
    (erase : Writes) (plan : (ResolutionNote.prefixErasure (CachedReplacement.storage src) src).toOption = some (erase,ignored))
    (meaning : OccurrenceErase.interpret src = some m)
    (residual : ResolutionNote.state (View.schedule src erase) = OccurrenceErase.residual m)
    (f : Removal.Original (emit src erase)) (rows : o.rows = f.rows) (tables : o.tables = f.tables)
    (lines : o.lines = f.lines) (named : o.root.named.file = f.root.named.file)
    (runtime : o.root.runtime.va = f.root.runtime.va) (mapping : LoadMapping.agrees o.root.programs f.root.programs)
    (s : PathFitting.Slot (emit src erase) name)
    (slot : PathFitting.acquire? (emit src erase) f (pathSelection force).tag name = some s)
    (seen : enrolled? f f.rows s.writes true false false = some second) (paid : Ready force f s second)
    (notesFit : let trace := (ResolutionNote.noteState (emit src erase).size).spans (emit src erase)
      (∀ a ∈ trace, a.stop ≤ (emit src erase).size) ∧ preserves (emit src erase) trace s.writes)
    (held : Removal.subscribers? src o.root o.rows (targets (erase ++ s.writes)) = some areas)
    (bound : ∀ a ∈ areas, a.stop ≤ src.size) (frame : preserves src areas (erase ++ s.writes)) :
    let out := emit (emit src erase) s.writes
    setPath? src name force = some out ∧
    OccurrenceErase.remaining src = some (ResolutionNote.state out) ∧
    (∀ a ∈ areas, a.bytes out = a.bytes src) ∧
    ∃ u : Removal.Original out, ∃ before, (pathSelection force).read o = some before ∧
      Removal.roleNames (pathSelection force).tag u.tables u.rows = some (before.map (fun ns => ns.dropLast ++ [name])) ∧
      (pathSelection force).pathFrame o u.tables u.rows ∧ u.lines = o.lines ∧
      u.root.named.file = o.root.named.file ∧ u.root.runtime.va = o.root.runtime.va ∧
      LoadMapping.agrees o.root.programs u.root.programs := by
  have checked := enrolled_of_trace f f.rows s.writes (by simpa only [View.schedule_eq,View.source_size] using paid.2.2.1)
    notesFit.1 notesFit.2 seen

  obtain ⟨_,picked⟩ := schedule_fitting (s := s) (force := force) ⟨f,second,slot,checked,paid⟩
  have joined : emit src (erase ++ s.writes) = emit (emit src erase) s.writes := List.foldl_append ..
  have next := (realizesReady paid checked).1
  have target : OccurrenceErase.remaining src = some (OccurrenceErase.residual m) := by
    simp [OccurrenceErase.remaining,meaning]
  have notes := next.notes.trans (by simpa only [View.schedule_eq] using residual)
  refine ⟨?_,notes ▸ target,fun a m => joined ▸ OldStorage.emit_keeps src _ _ a frame m (bound a m),?_⟩
  · simp [setPath?,gate,invalidated?,invalidateWith?,CacheEdit.invalidateAt?,o.selected,plan,target,residual,f.selected,
      picked,held,frame,joined,guard]
    rw [ite_eq_left ⟨⟨⟨⟨⟨rows,tables⟩,lines⟩,named⟩,runtime⟩,mapping⟩,ite_eq_left bound]
    rfl
  · obtain ⟨k,u,b,_,_,_,read,final,other,deps,dyn,va,layers,_⟩ := next
    have eq : k = f := Option.some.inj (k.selected.symm.trans f.selected)
    subst k
    exact ⟨u,b,by simpa only [Selection.read,rows,tables] using read,final,
      by simpa only [Selection.pathFrame,rows,tables] using other,
      deps.trans lines.symm,dyn.trans named.symm,va.trans runtime.symm,LoadMapping.agrees_trans mapping layers⟩

theorem invalidated_notes (selected : invalidated? src name force = some out) :
    OccurrenceErase.remaining src = some (ResolutionNote.state out) := invalidateWith_notes selected

private theorem marked_startup {s : Removal.Original src} (read : ResolutionNote.inspect src = .ok v)
    (live : ¬ (v.named = none ∧ v.runtime = [])) :
    Removal.protected? src s.root s.rows s.rows true = none := by
  simp [Removal.protected?,Removal.licensesStartup?,read,live,guard,bind,Option.bind,
    Except.toOption]
  split <;> first | rfl | split <;> rfl

theorem addWithCache_prior (first : add? src ns = some out) : addWithCache? src ns = some out := by
  cases h : prepare? src ns with
  | none => simp [add?,checkedPlan?,h] at first
  | some p =>
    cases read : ResolutionNote.inspect src with
    | error e => simpa [addWithCache?,read,Except.toOption] using first
    | ok v =>
      by_cases absent : v.named = none ∧ v.runtime = []
      · simpa [addWithCache?,read,Except.toOption,absent.1,absent.2] using first
      · have seen := p.input.startup
        change (Removal.protected? src p.input.original.root p.input.original.rows p.input.original.rows true).isSome = true at seen
        simp [marked_startup read absent] at seen

/-- On the projected erasure, any winning plan must satisfy the original subscribers and
    preserve the residual NOTE observation. Its dependency readings come from the row inverse. -/
theorem add_cached_from (o : Removal.Original src) (active : ns.isEmpty = false)
    (inspected : ResolutionNote.inspect src = .ok cache) (present : ¬ (cache.named = none ∧ cache.runtime = []))
    (erase : Writes) (plan : CacheEdit.residualFor? o true = some (erase,ignored))
    (target : OccurrenceErase.remaining src = some (ResolutionNote.state (View.schedule src erase)))
    (f : Removal.Original (emit src erase)) (rows : o.rows = f.rows) (tables : o.tables = f.tables)
    (lines : o.lines = f.lines) (named : o.root.named.file = f.root.named.file)
    (runtime : o.root.runtime.va = f.root.runtime.va) (mapping : LoadMapping.agrees o.root.programs f.root.programs)
    (capacity : Source (emit src erase) ns .needed (some o.nameFields))
    (resources : ∀ p : Plan (emit src erase) ns, prepare? (emit src erase) ns .needed (some o.nameFields) = some p →
      o.supplies Removal.associations p.rows (erase ++ p.input.writes) ∧
      o.supplies Removal.versionRequirements p.rows (erase ++ p.input.writes) ∧
      ResolutionNote.state (View.schedule (emit src erase) p.input.writes) = ResolutionNote.state (emit src erase) ∧
      ∃ areas, Removal.subscribers? src o.root o.rows (targets (erase ++ p.input.writes)) = some areas ∧
        (∀ a ∈ areas, a.stop ≤ src.size) ∧ preserves src areas (erase ++ p.input.writes)) :
    ∃ out areas ws r, addWithCache? src ns = some out ∧ out = emit src (erase ++ ws) ∧
      Removal.observe out = some (r,o.lines.map (ordered ns ++ ·)) ∧
      OccurrenceErase.remaining src = some (ResolutionNote.state out) ∧
      Removal.subscribers? src o.root o.rows (targets (erase ++ ws)) = some areas ∧
      (∀ a ∈ areas, a.bytes out = a.bytes src) ∧
      Removal.symbolAssociations? out = Removal.symbolAssociations? src ∧ Removal.runtimeVersions? out = Removal.runtimeVersions? src := by
  obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp (feasible capacity)
  obtain ⟨indices,needs,agree,areas,sites,bound,paid⟩ := resources p hp
  have equal : emit src (erase ++ p.input.writes) = p.rows.output := by
    simp only [Input.writes,emit,List.foldl_append,Removal.FilePlan.output,p.located,p.encoded]
  have allowed := p.answers_of_source o _ equal indices needs
  have checked : checkedPlan? (emit src erase) ns (fun _ => o) (initial := some o.nameFields) = some p := Option.filter_eq_some_iff.mpr ⟨hp,allowed⟩
  have combined : CacheEdit.invalidateAt? o (dependencySchedule? o · ns) (CacheEdit.residualFor? o true) = some (emit src (erase ++ p.input.writes)) := by
    simp [CacheEdit.invalidateAt?,dependencySchedule?,checked,CacheEdit.retained?,plan,target,f.selected,agree,sites,paid,guard]
    rw [ite_eq_left ⟨⟨⟨⟨⟨rows,tables⟩,lines⟩,named⟩,runtime⟩,mapping⟩,ite_eq_left bound]
    rfl
  have same : p.input.original = f := Option.some.inj (p.input.original.selected.symm.trans f.selected)
  refine ⟨_,areas,p.input.writes,p.rows.after,?_,rfl,?_,CacheEdit.invalidateAt_notes combined,sites,?_,equal ▸ answers_read o p allowed⟩
  · simp [addWithCache?,active,inspected,Except.toOption,present,o.selected,combined]
  · rw [equal,p.rows.realizes.2.2.1,p.lines,same,← lines]
    rfl
  · exact fun a m => OldStorage.emit_keeps src _ _ a paid m (bound a m)

end ElfTheory.Addition
