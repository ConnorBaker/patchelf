import ElfTheory.Removal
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

inductive Selection where | needed | soname
  deriving DecidableEq

def Selection.tag : Selection → Nat | .needed => 1 | .soname => 14

/-- One occurrence equation interpreted either as byte names or as table indices. -/
def Selection.replace (s : Selection) (new old : List α) :=
  match s with | .needed => new ++ old | .soname => old.dropLast ++ new

private def Selection.dependencies (s : Selection) (requests : List ByteArray) (old : List (List ByteArray)) :=
  match s with | .needed => old.map (ordered requests ++ ·) | .soname => old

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
  have cons (r : Removal.Row) (rest : List Removal.Row) : NeededRead.values (r::rest) tag =
      if r.1 = tag then r.2 :: NeededRead.values rest tag else NeededRead.values rest tag := by
    rcases r with ⟨kind,v⟩; by_cases h : kind = tag <;> simp [NeededRead.values,h]
  induction rs generalizing indices with
  | nil => simp [occupants,NeededRead.values,List.filterMap_map,Function.comp_def,other]
  | cons r rs ih =>
    rcases r with ⟨kind,v⟩
    by_cases dep : kind = tag
    · subst kind
      cases indices with
      | nil => simpa [occupants,List.filter_cons,other] using ih []
      | cons j js =>
        obtain ⟨n,f⟩ := ih js
        simp [occupants,cons,n,other,f]
    · obtain ⟨n,f⟩ := ih indices
      simp [occupants,dep,cons,n,List.filter_cons,f]

/-- Existing selected rows and then rows starting at the old stop hold the result. -/
def Selection.word (s : Selection) (o : Removal.Original src) : Nat → Nat :=
  let live := o.rows.dropLast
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

/-- Source reads, new spellings and the stopped row encoding, before publication. -/
structure Input (src : ByteArray) (requests : List ByteArray) (which := Selection.needed) where
  original : Removal.Original src
  before : List (List ByteArray)
  readBefore : Removal.roleNames which.tag original.tables original.rows = some before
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

def input? (src : ByteArray) (requests : List ByteArray) (moved : Bool) (which := Selection.needed) :
    Option (Input src requests which) := do
  let orig ← Removal.original? src
  let tag := which.tag
  let ⟨before,known⟩ ← (Removal.roleNames tag orig.tables orig.rows).attach
  let ns := ordered requests
  let held ← Removal.protected? src orig.root orig.rows orig.rows
  let goals := fun rows => which.replace (ns.map Sum.inr) ((NeededRead.values rows tag).map Sum.inl)
  let solve := fun {file : ByteArray} (o : Removal.Original file) =>
    assign src held orig.root.f.width (which.word orig) o.tables 0 (goals o.rows)
  let binding : Writes → Option ((ws : Writes) × (o : Removal.Original (emit src ws)) × Assignment o.tables (goals o.rows)) := fun ws => do
    let o ← Removal.original? (emit src ws)
    return ⟨ws,o,← solve o⟩
  let ⟨stage,o,indices,answers⟩ ← (solve orig).map (fun is => ⟨[],orig,is⟩) <|> ((stage? src ns moved).bind binding)
  let file := emit src stage
  if source : file.size = src.size ∧ o.root.named.file = orig.root.named.file ∧
      o.root.runtime.va = orig.root.runtime.va ∧ o.lines = orig.lines ∧
      LoadMapping.agrees orig.root.programs o.root.programs then
    if prior : Removal.roleNames tag o.tables o.rows = some before then
      let old := o.rows.dropLast
      let live := occupants tag old indices
      let f := o.root.f
      let table := o.root.named.file.bytes file
      let (_,term) ← (Named.cellAt f table live.length).toOption
      let after : List Removal.Row := live ++ [(0,term)]
      if room : (∀ r ∈ live, r.1 ≠ 0) ∧ live.length < table.size / (2*f.width) ∧
          ∀ r ∈ after, r.1 < 256^f.width ∧ r.2 < 256^f.width then
        have encoded := (DynamicRows.write_reads f table live term room.1 room.2.1 room.2.2).2
        have declared (p : Removal.Row → Bool) (apart : ∀ i, p (tag,i) = false) (null : ∀ i, p (0,i) = false) :
            after.filter p = o.rows.filter p := by
          obtain ⟨all,z,shape,_,_,_⟩ := scanned o.scan
          have kept := (projections tag old indices p apart).2
          simpa [after,live,old,shape,null] using kept
        have keys : Removal.key after = Removal.key o.rows :=
          declared (fun r => r.1 == 5 || r.1 == 10) (by intro i; cases which <;> rfl) (by intro i; rfl)
        have selected : Removal.roleNames tag o.tables after = some (before.map (which.replace (ordered requests))) := by
          have val := (projections tag old indices (fun _ => false) (by simp)).1
          have ix : NeededRead.values after tag = indices := by
            cases which <;> simpa [after,NeededRead.values,List.filterMap_append,live,tag,Selection.tag] using val
          unfold Removal.roleNames; rw [ix]
          exact Removal.mapM_image prior fun t m os found =>
            (answers t m).trans (congrArg some (wanted_names which t ns _ found))
        have needed : Removal.names o.tables after = some (which.dependencies requests orig.lines) := by
          cases which with
          | needed =>
            have eq := Option.some.inj (orig.nameRead.symm.trans known)
            rw [←eq] at selected
            exact selected
          | soname =>
            have kept := declared (fun r => r.1 == 1) (by simp [tag,Selection.tag]) (by simp)
            have vals : NeededRead.values after 1 = NeededRead.values o.rows 1 := by rw [values_filter,kept,←values_filter]
            change Removal.roleNames 1 o.tables after = some orig.lines
            unfold Removal.roleNames; rw [vals,←source.2.2.2.1]
            exact o.nameRead
        return ⟨orig,before,known,stage,o,source.1,⟨source.2.1,source.2.2.1⟩,source.2.2.2.2,_,after,encoded,
          keys,selected,needed⟩
      else none
    else none
  else none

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

private theorem place_raw {o : Removal.Original src}
    {after raw encoded desired keys reads p} (placed : o.place? after raw encoded desired keys reads = some p) :
    p.val.raw = raw := by
  cases h : o.support? after raw with
  | none => simp [Removal.Original.place?,h,Option.attach] at placed
  | some xs =>
    by_cases room : Removal.licensed o raw xs
    · simp [Removal.Original.place?,h,Option.attach,room] at placed
      rw [←placed]
    · simp [Removal.Original.place?,h,Option.attach,room] at placed

private def qualify? (i : Input src ns which) : Option (Plan src ns which) := do
  let ⟨spans,found⟩ ← i.protection?.attach
  if frame : (∀ a ∈ spans, a.stop ≤ src.size) ∧ preserves src spans i.writes then
    let ⟨⟨p,ok⟩,built⟩ ← (i.bound.place? i.after i.raw i.encoded _ i.samePools i.named).attach
    return ⟨i,p,ok.1,place_raw built,ok.2.1,ok.2.2,spans,found,frame⟩
  else none

def prepare? (src : ByteArray) (requests : List ByteArray) (which := Selection.needed) :=
  [false,true].findSome? fun moved => (input? src requests moved which).bind qualify?

def add? (src : ByteArray) (requests : List ByteArray) :=
  (prepare? src requests).map (fun p => p.rows.output)

/-- Original qualifying resources: one table binding and encoded row sequence, old
    subscribers through the complete writes, and a licensed fixed-size row publication. -/
def Source (src : ByteArray) (requests : List ByteArray) (which := Selection.needed) : Prop :=
  ∃ (moved : Bool) (i : Input src requests which) (spans extra : List Area), input? src requests moved which = some i ∧
    i.protection? = some spans ∧ ((∀ a ∈ spans, a.stop ≤ src.size) ∧ preserves src spans i.writes) ∧
    i.bound.support? i.after i.raw = some extra ∧ Removal.licensed i.bound i.raw extra

private theorem feasible (h : Source src requests which) : (prepare? src requests which).isSome := by
  obtain ⟨m,i,spans,extra,bound,found,framed,support,room⟩ := h
  apply List.findSome?_isSome_iff.mpr
  exact ⟨m,by cases m <;> simp,by
      simp [bound,qualify?,found,framed.2,Removal.Original.place?,support,room,Option.attach]
      exact framed.1⟩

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
  · intro a ha
    have equal := OldStorage.emit_keeps src p.input.writes p.spans a p.frame.2 ha (p.frame.1 a ha)
    simpa only [Input.writes,emit,List.foldl_append,Removal.FilePlan.output,p.located,p.encoded] using equal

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
  · simpa [soname,p.input.original.selected,Selection.tag] using p.input.readBefore
  · have law := p.input.selected
    rw [show Selection.soname.replace (ordered [name]) = fun xs : List ByteArray => xs.dropLast ++ [name] from rfl] at law
    simpa [soname,fresh.selected,rows,tables,p.located,p.resultRows,Selection.tag] using law
  · simpa only [rows,lines,p.lines,Selection.dependencies] using fresh.observed
  · intro a ha
    have equal := OldStorage.emit_keeps src p.input.writes p.spans a p.frame.2 ha (p.frame.1 a ha)
    simpa only [Input.writes,emit,List.foldl_append,Removal.FilePlan.output,p.located,p.encoded] using equal

end ElfTheory.Addition
