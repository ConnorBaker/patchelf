import ElfTheory.PathFitting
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
private def stage? (src : ByteArray) (names : List ByteArray) (moved : Bool) : Option Writes := do
  let ⟨l,el⟩ ← (VersionOwners.route src).attach
  let ⟨roles,er⟩ ← (VersionOwners.observe src).attach
  let base := TableExtent.original l
  let (_,packed) ← (names.mapM intern).run (base.bytes src)
  if packed.size == base.len then return []
  let i : TableReplacement.Input src := ⟨l,el,roles,er,packed.size⟩
  let p ← i.prepare? moved
  let file := p.fields.materialize src i.length
  let ws := [(p.fields.target.pos+base.len,packed.extract base.len packed.size)]
  let keep := p.layout.frame ++ ((PoolUses.queryWith p.sites file.size p.layout).spans file) ++
    ((PoolUses.query file.size p.layout).spans file) ++ [base,⟨p.fields.target.pos,base.len⟩]
  guard (p.fields.target.stop ≤ file.size && preserves file keep ws)
  return p.fields.schedule src ++ ws

inductive Selection where | needed | soname | rpath | runpath
  deriving DecidableEq

def Selection.tag : Selection → Nat | .needed => 1 | .soname => 14 | .rpath => 15 | .runpath => 29

/-- When a path changes mode its existing operand belongs to the requested sequence. -/
private def retag (old new : Nat) (rows : List Removal.Row) :=
  rows.map fun (k,i) => (if k == old then new else k,i)

def Selection.rows (s : Selection) (rows : List Removal.Row) :=
  match s with | .rpath => retag 29 15 rows | .runpath => retag 15 29 rows | _ => rows

def Selection.read (s : Selection) (o : Removal.Original src) :=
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

private abbrev cell (b : ByteArray) (i : Nat) := b[i]?.getD 0

private def hasSpelling (t name : ByteArray) (i : Nat) :=
  (Spelling.requirements 0 t.size i name).any fun q => q.all fun (p,b) => p.read (cell t) == b

private theorem matches_iff : hasSpelling t n i ↔ Indirect.spelling t i = some n := by
  have same := Spelling.pool_file t 0 t.size (by omega)
  simp at same
  rw [← show Spelling.atIndex 0 t.size i (cell t) = Indirect.spelling t i by
    rw [Spelling.atIndex]; exact congrArg (fun b => Indirect.spelling b i) same,Spelling.at_iff]
  cases h : Spelling.requirements 0 t.size i n <;> simp [hasSpelling,h,Coordinates.Satisfies,Prod.forall]

/-- Which representations of this resident operand respect its original subscribers? -/
def wordFits (src : ByteArray) (held : List Area) (width pos i : Nat) :=
  i < 256^width && (Word.requestAt pos i width).all (NeededPool.license src.size (cell src)
    (fun j => !held.any (fun a => a.pos ≤ j && j < a.stop)))

def resident? (src : ByteArray) (held : List Area) (width pos : Nat) (tables : List ByteArray) (want : ByteArray → ByteArray) :=
  let limit := (tables.headD .empty).size
  let views := tables.map fun t => (t,want t)
  ((Word.readAt src pos width).toList ++ List.range limit).find? fun i =>
    i < limit && views.all (fun (t,n) => hasSpelling t n i) && wordFits src held width pos i

theorem resident_iff : (resident? src held width pos tables want).isSome ↔
    ∃ i < (tables.headD .empty).size, (∀ t ∈ tables, Indirect.spelling t i = some (want t)) ∧ wordFits src held width pos i := by
  simp only [resident?,List.find?_isSome,List.mem_append,List.mem_range,Bool.and_eq_true,
    decide_eq_true_eq,List.all_map,Function.comp_apply,List.all_eq_true,matches_iff]
  grind

/-- A retained source index or a requested literal. The file entry requires each
    original selected index to decode in every participating bounded pool. -/
abbrev Goal := Nat ⊕ ByteArray
def meaning (t : ByteArray) (g : Goal) := g.elim (fun i => (Indirect.spelling t i).getD .empty) id
abbrev Assignment (ts : List ByteArray) (gs : List Goal) :=
  {is : List Nat // ∀ t ∈ ts, is.mapM (Indirect.spelling t) = some (gs.map (meaning t))}

/-- Each original offset retains its meaning in each table; each literal changes it.
    The chosen representation carries those readings through the entire sequence. -/
def assign (src : ByteArray) (held : List Area) (w : Nat) (word : Nat → Nat) (ts : List ByteArray)
    (j : Nat) : (gs : List Goal) → Option (Assignment ts gs)
  | [] => some ⟨[], by simp⟩
  | g :: gs => do
    let ⟨i,hit⟩ ← (resident? src held w (word j) ts (meaning · g)).attach
    let ⟨is,rest⟩ ← assign src held w word ts (j+1) gs
    return ⟨i :: is,by
      have ok := List.find?_some hit
      simp only [Bool.and_eq_true,List.all_map,Function.comp_apply,List.all_eq_true,matches_iff] at ok
      intro t m; simp [List.mapM_cons,ok.1.2 t m,rest t m]⟩

/-- Source witnesses suffice to obtain indices with their per-table meanings.
    The file entry supplies the row addresses and licenses their joint serialization. -/
theorem assign_of_resident {word : Nat → Nat} {gs : List Goal} (h : ∀ x ∈ gs.zipIdx j, ∃ i < (ts.headD .empty).size,
    (∀ t ∈ ts, Indirect.spelling t i = some (meaning t x.1)) ∧ wordFits src held width (word x.2) i) :
    (assign src held width word ts j gs).isSome := by
  induction gs generalizing j with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨i,hit⟩ := Option.isSome_iff_exists.mp (resident_iff.mpr (h (g,j) (by simp)))
    have tail := ih (j := j+1) fun x hx => h x (by simp [hx])
    obtain ⟨as,rest⟩ := Option.isSome_iff_exists.mp tail
    simp [assign,hit,rest,Option.attach]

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

private def inputUsing? (orig : Removal.Original src) (requests : List ByteArray) (moved : Bool) (which := Selection.needed) (rewrite : Option Writes := none) :
    Option (Input src requests which) := do
  let tag := which.tag
  let ⟨before,known⟩ ← (which.read orig).attach
  let ns := ordered requests
  let held ← Removal.protected? src orig.root orig.rows orig.rows
  let goals := fun rows => which.replace (ns.map Sum.inr) ((NeededRead.values (which.rows rows) tag).map Sum.inl)
  let solve := fun {file : ByteArray} (o : Removal.Original file) =>
    assign src held orig.root.f.width (which.word orig) o.tables 0 (goals o.rows)
  let binding : Writes → Option ((ws : Writes) × (o : Removal.Original (emit src ws)) × Assignment o.tables (goals o.rows)) := fun ws => do
    let o ← Removal.original? (emit src ws)
    return ⟨ws,o,← solve o⟩
  let ⟨stage,o,indices,answers⟩ ← match rewrite with
    | some ws => binding ws
    | none => (solve orig).map (fun is => ⟨[],orig,is⟩) <|> ((stage? src ns moved).bind binding)
  let file := emit src stage
  if source : file.size = src.size ∧ o.root.named.file = orig.root.named.file ∧
      o.root.runtime.va = orig.root.runtime.va ∧ o.lines = orig.lines ∧
      LoadMapping.agrees orig.root.programs o.root.programs then
    let ⟨staged,knownStage⟩ ← (which.read o).attach
    guard (rewrite.isSome || staged == before)
    if prior : staged.map (which.replace ns) = before.map (which.replace ns) then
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
        have keys : Removal.key after = Removal.key o.rows :=
          by
            have eq := declared (fun r => r.1 == 5 || r.1 == 10) (by intro i; cases which <;> rfl) (by intro i; rfl)
            cases which <;> try exact eq
            all_goals exact eq.trans (retag_filter _ _ _ _ (by simp) (by simp))
        have selected : Removal.roleNames tag o.tables after = some (before.map (which.replace (ordered requests))) := by
          have val := (projections tag old indices (fun _ => false) (by simp)).1
          have ix : NeededRead.values after tag = indices := by
            cases which <;> simpa [after,NeededRead.values,List.filterMap_append,live,tag,Selection.tag] using val
          unfold Removal.roleNames; rw [ix]
          rw [← prior]
          exact Removal.mapM_image (show Removal.roleNames tag o.tables (which.rows o.rows) = some staged from knownStage) fun t m os found =>
            (answers t m).trans (congrArg some (wanted_names which t ns _ found))
        have needed : Removal.names o.tables after = some (which.dependencies requests orig.lines) := by
          cases which with
          | needed =>
            have eq := Option.some.inj (orig.nameRead.symm.trans known)
            rw [←eq] at selected
            exact selected
          | soname | rpath | runpath =>
            have kept := declared (fun r => r.1 == 1) (by simp [tag,Selection.tag]) (by simp)
            have vals : NeededRead.values after 1 = NeededRead.values o.rows 1 := by
              rw [values_filter,kept,values_filter]
              first | rfl | exact congrArg (List.map Prod.snd) (retag_filter _ _ _ _ (by simp) (by simp))
            change Removal.roleNames 1 o.tables after = some orig.lines
            unfold Removal.roleNames; rw [vals,←source.2.2.2.1]
            exact o.nameRead
        if frame : which.pathFrame orig o.tables after then
          return ⟨orig,before,known,stage,o,source.1,⟨source.2.1,source.2.2.1⟩,source.2.2.2.2,_,after,encoded,
            keys,selected,needed,frame⟩
        else none
      else none
    else none
  else none

def input? (src : ByteArray) (requests : List ByteArray) (moved : Bool) (which := Selection.needed) :=
  (Removal.original? src).bind fun o => inputUsing? o requests moved which

private def Input.writes (i : Input src ns which) := i.stage ++ [(i.bound.root.named.file.pos,i.raw)]

/-- Enroll original subscribers and original startup slots through both stages. -/
def Input.protection? (i : Input src ns which) : Option (List Area) := do
  let g := i.original.root
  let seen ← Removal.subscribers? src g i.original.rows (i.writes.map fun (p,b) => ⟨p,b.size⟩)
  let _ ← Removal.licensesStartup? src g i.original.rows i.after seen
  return seen

structure Plan (src : ByteArray) (requests : List ByteArray) (which := Selection.needed) where
  input : Input src requests which
  rows : Removal.FilePlan (emit src input.stage)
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

private def qualify? (i : Input src ns which) : Option {p : Plan src ns which // p.input = i} := do
  let ⟨spans,found⟩ ← i.protection?.attach
  if frame : (∀ a ∈ spans, a.stop ≤ src.size) ∧ preserves src spans i.writes then
    let ⟨p,input,after,lines,raw⟩ ← i.bound.place? i.after i.raw i.encoded _ i.samePools i.named
    return ⟨⟨i,p,input,raw,after,lines,spans,found,frame⟩,rfl⟩
  else none

abbrev Input.Same (i : Input src ns which) (ws : Writes) :=
  i.stage = ws ∧ i.raw = i.bound.root.named.file.bytes (emit src i.stage) ∧
    i.bound.root.named.file.stop ≤ (emit src i.stage).size ∧ i.after = i.original.rows

private theorem Plan.same_output (p : Plan src ns which) (h : p.input.Same ws) :
    p.rows.output = emit src ws := by
  change emit _ [(p.rows.input.root.named.file.pos,p.rows.raw)] = _
  rw [p.located,p.encoded,h.2.1,PathFitting.write_same _ _ h.2.2.1,h.1]

def fittingInput? (src name : ByteArray) (which : Selection) :
    Option ((s : PathFitting.Slot src name) × {i : Input src [name] which // i.Same s.writes}) := do
  let o ← Removal.original? src
  let s ← PathFitting.acquire? src o which.tag name
  let i ← inputUsing? o [name] false which (some s.writes)
  if h : i.Same s.writes then return ⟨s,i,h⟩ else none

/-- Only a fully qualified binding can preempt the existing placements. -/
def fitted? (src name : ByteArray) (which : Selection) :
    Option ((s : PathFitting.Slot src name) × {p : Plan src [name] which // p.rows.output = emit src s.writes}) := do
  let ⟨s,i,same⟩ ← fittingInput? src name which
  let ⟨p,eq⟩ ← qualify? i
  return ⟨s,p,p.same_output (eq ▸ same)⟩

private def fitChoice? (src : ByteArray) (which : Selection) : (ns : List ByteArray) → Option (Plan src ns which)
  | [name] => if which = .rpath ∨ which = .runpath then (fitted? src name which).map (fun c => c.2.val) else none
  | _ => none

def prepare? (src : ByteArray) (requests : List ByteArray) (which := Selection.needed) :=
  fitChoice? src which requests <|> [false,true].findSome? fun moved =>
    (input? src requests moved which).bind fun i => (qualify? i).map Subtype.val

def add? (src : ByteArray) (requests : List ByteArray) :=
  (prepare? src requests).map (fun p => p.rows.output)

/-- Capacity of both publication stages, measured before writing either table. -/
def Input.Qualified (i : Input src ns which) (binding : Prop) : Prop := ∃ (spans extra : List Area), binding ∧
  i.protection? = some spans ∧ ((∀ a ∈ spans, a.stop ≤ src.size) ∧ preserves src spans i.writes) ∧
  i.bound.support? i.after i.raw = some extra ∧ Removal.licensed i.bound i.raw extra

private theorem Input.admitted (capacity : i.Qualified binding) : binding ∧ (qualify? i).isSome := by
  obtain ⟨spans,extra,h,found,framed,support,room⟩ := capacity
  exact ⟨h,by
    simp [qualify?,found,framed.2,Removal.Original.place?,support,room,Option.attach]
    exact framed.1⟩

def Source (src : ByteArray) (requests : List ByteArray) (which := Selection.needed) : Prop :=
  ∃ (moved : Bool) (i : Input src requests which), i.Qualified (input? src requests moved which = some i)

private theorem feasible (h : Source src requests which) : (prepare? src requests which).isSome := by
  obtain ⟨m,i,paid⟩ := h
  obtain ⟨bound,admitted⟩ := Input.admitted (i := i) paid
  unfold prepare?
  cases fitChoice? src which requests <;> first | rfl | skip
  exact List.findSome?_isSome_iff.mpr ⟨m,by cases m <;> simp,by simpa [bound] using admitted⟩

theorem from_source (h : Source src requests) : ∃ (p : Plan src requests) (out : ByteArray),
    prepare? src requests = some p ∧ add? src requests = some out ∧ out.size = src.size ∧
    Removal.observe src = some (p.input.original.rows,p.input.original.lines) ∧
    Removal.observe out = some (p.rows.after,p.input.original.lines.map (ordered requests ++ ·)) ∧
    (Removal.roots out.size).run.run out = .ok p.input.bound.root ∧
    ∀ a ∈ p.spans, a.bytes out = a.bytes src := by
  obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp (feasible h)
  refine ⟨p,?_⟩
  have effect := p.rows.realizes
  refine ⟨_,hp,by simp [add?,hp],effect.1.trans p.input.sized,p.input.original.observed,?_,?_,?_⟩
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
  return !(← soname src).all (fun lines => lines.getLast? == some name)

def setSoname? (src name : ByteArray) : Option ByteArray := do
  if ← changesSoname? src name then
    return (← prepare? src [name] .soname).rows.output
  return src

theorem soname_unchanged (same : changesSoname? src name = some false) :
    setSoname? src name = some src := by simp [setSoname?,same]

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
  let tag := if (NeededRead.values o.rows 29).isEmpty then 15 else 29
  let paths ← Removal.roleNames tag o.tables o.rows
  let names := paths.map (fun xs => xs.getLast?.getD .empty)
  let name ← names.head?
  guard (names.all (· == name))
  return name

/-- Conversion precedes spelling equality. Empty on an originally pathless file
    preserves absence. Mixed modes and multiple opposite tags need a different election. -/
def changesPath? (src name : ByteArray) (force : Bool) : Option Bool := do
  let o ← Removal.original? src
  let s := pathSelection force
  let here := NeededRead.values o.rows s.tag
  let other := NeededRead.values o.rows (pathSelection (!force)).tag
  guard (other.isEmpty || (here.isEmpty && other.length == 1))
  if other.isEmpty && !here.isEmpty then
    if (← s.read o).all (fun xs => xs.getLast? == some name) then return false
  let cache ← (ResolutionNote.inspect src).toOption
  guard (cache.named.isNone && cache.runtime.isEmpty)
  return !(here.isEmpty && other.isEmpty && name.isEmpty)

def setPath? (src name : ByteArray) (force := false) : Option ByteArray := do
  if ← changesPath? src name force then
    return (← prepare? src [name] (pathSelection force)).rows.output
  return src

theorem path_unchanged (same : changesPath? src name force = some false) :
    setPath? src name force = some src := by simp [setPath?,same]

/-- Ordered occurrences through the named, section-linked, and loader tables. -/
def pathNames (src : ByteArray) (force : Bool) := do
  let o ← Removal.original? src
  Removal.roleNames (pathSelection force).tag o.tables o.rows

abbrev PathEffect (src name : ByteArray) (force : Bool) : Prop :=
    ∃ (p : Plan src [name] (pathSelection force)) (out : ByteArray),
      prepare? src [name] (pathSelection force) = some p ∧ setPath? src name force = some out ∧
      out.size = src.size ∧ pathNames out force = some (p.input.before.map (fun xs => xs.dropLast ++ [name])) ∧
      (∃ fresh : Removal.Original out, NeededRead.values fresh.rows (pathSelection (!force)).tag = [] ∧
        Removal.roleNames 14 fresh.tables fresh.rows = soname src) ∧
      Removal.observe src = some (p.input.original.rows,p.input.original.lines) ∧
      Removal.observe out = some (p.rows.after,p.input.original.lines) ∧ ∀ a ∈ p.spans, a.bytes out = a.bytes src

private theorem path_effect (changed : changesPath? src name force = some true)
    (selected : (prepare? src [name] (pathSelection force)).isSome) : PathEffect src name force := by
  obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp selected
  obtain ⟨sz,⟨fresh,_,rows,tables,lines⟩,_⟩ := p.rows.capture
  refine ⟨p,_,hp,by simp [setPath?,changed,hp],sz.trans p.input.sized,?_,?_,p.input.original.observed,?_,?_⟩
  · have sel := p.input.selected
    rw [show (pathSelection force).replace (ordered [name]) = fun xs : List ByteArray => xs.dropLast ++ [name] by cases force <;> rfl] at sel
    simpa [pathNames,fresh.selected,rows,tables,p.located,p.resultRows] using sel
  · refine ⟨fresh,?_⟩
    have framed := p.input.pathFrame
    cases force <;> simp [Selection.pathFrame,pathSelection,Bool.and_eq_true] at framed <;>
      simpa [rows,tables,p.located,p.resultRows,soname,p.input.original.selected,pathSelection,Selection.tag] using And.intro framed.1.1 framed.2
  · cases force <;> simpa only [rows,lines,p.lines,pathSelection,Selection.dependencies] using fresh.observed
  · exact p.keeps

theorem path_from_source (changed : changesPath? src name force = some true)
    (capacity : Source src [name] (pathSelection force)) : PathEffect src name force :=
  path_effect changed (feasible capacity)

/-- An original fitting slot, compatible staged readings and row encoding, and
    the ordinary original-file licenses. The exact published bytes are determined. -/
def FittingSource (which : Selection) (s : PathFitting.Slot src name) : Prop :=
  ∃ i : {i : Input src [name] which // i.Same s.writes},
    i.val.Qualified (fittingInput? src name which = some ⟨s,i⟩)

theorem path_fitting_from_source {s : PathFitting.Slot src name} (changed : changesPath? src name force = some true)
    (capacity : FittingSource (pathSelection force) s) :
    setPath? src name force = some (emit src s.writes) ∧ PathEffect src name force ∧
      Removal.observe (emit src s.writes) = Removal.observe src := by
  obtain ⟨i,paid⟩ := capacity
  obtain ⟨bound,yes⟩ := Input.admitted (i := i.val) paid
  obtain ⟨q,chosen⟩ := Option.isSome_iff_exists.mp yes
  have mode : pathSelection force = .rpath ∨ pathSelection force = .runpath := by cases force <;> simp [pathSelection]
  have hp : prepare? src [name] (pathSelection force) = some q.val := by
    simp [prepare?,fitChoice?,mode,fitted?,bound,chosen]
  have same : q.val.input.Same s.writes := q.property.symm ▸ i.property
  refine ⟨by simpa [setPath?,changed,hp] using congrArg some (q.val.same_output same),
    path_effect changed (Option.isSome_of_eq_some hp),?_⟩
  have obs := q.val.rows.realizes.2.2.1
  rw [q.val.same_output same,q.val.resultRows,same.2.2.2,q.val.lines] at obs
  cases force <;> simpa [q.val.input.original.observed,pathSelection,Selection.dependencies] using obs

end ElfTheory.Addition
