import ElfTheory.DynamicRows
import ElfTheory.RemovalNames
import ElfTheory.PoolUses
import ElfTheory.RelocationTargets
import Editor.DynamicStartup
import Editor.Frame
import Editor.ResolutionView

namespace ElfTheory.Removal
open Editor Editor.Header Acquisition
abbrev Row := Dynamic.WordRow

structure Roots where
  f : Format
  machine : Nat
  programs : Array Entry
  sections : Array Entry
  runtime : Entry
  named : Entry
  strings : Area
  linked : Area
  pages : List Nat

private def single : List α → Reading α
  | [x] => pure x
  | _ => throw "absent or ambiguous ELF root"

/-- The two DYNAMIC electors and the section-relative name pools are original directory reads. -/
def roots (size : Nat) (anyFormat := false) : Reading Roots := do
  let head ← fetch ⟨0,64⟩
  if anyFormat then liftExcept (check head)
  else unless editFormat head do throw "requires ELF64 little endian"
  let f := format head
  let ps ← LinkedOwners.entriesAt head size true
  let ss ← LinkedOwners.entriesAt head size false
  let namedAt := fun n => LinkedOwners.label head ss n s!"cannot find section '{n}'. The input file is most likely statically linked"
  let named ← namedAt ".dynamic"
  let strings ← namedAt ".dynstr"
  let some linked := ss[named.info]? | throw "unavailable sh_link"
  let rt ← single (ps.toList.filter (·.kind == 2))
  let pages := pageSizes.filter (compatible ps)
  unless named.kind == 6 && strings.kind == 3 && linked.kind == 3 && named.file == rt.file &&
      named.va == rt.va && rt.file.pos % f.width == 0 && rt.file.len % (2*f.width) == 0 && rt.file.len ≤ rt.extent &&
      (← NeededRead.mapped ps rt.va rt.file.len pages) == rt.file do throw "named and loaded DYNAMIC disagree"
  return ⟨f,← liftExcept (f.read head 18 2),ps,ss,rt,named,strings.file,linked.file,pages⟩

/-- A representation-independent identity witness. An empty-valued PATH row
    still counts as present, and both original DYNAMIC selectors must agree. -/
def pathless? (src : ByteArray) : Option ByteArray := do
  let g ← ((roots src.size true).run.run src).toOption
  let rows ← (DynamicRows.scan g.f (g.named.file.bytes src)).toOption
  guard (rows.all fun r => r.1 != 15 && r.1 != 29)
  return src

/-- Named, linked and loader string lookups retain their own bounds and origins. -/
def pools (g : Roots) (metadata : List Row) : Reading (List ByteArray) := do
  let va ← single (NeededRead.values metadata 5)
  let size ← single (NeededRead.values metadata 10)
  let table ← NeededRead.mapped g.programs va size g.pages
  [g.strings,g.linked,table].mapM fun a => do
    let bs ← fetch a
    unless bs.size == a.len && a.len > 0 && bs[a.len-1]? == some 0 do throw "invalid bounded string table"
    return bs

abbrev Observation := List Row × List (List ByteArray)
structure Original (src : ByteArray) (anyFormat := false) where
  root : Roots
  rows : List Row
  tables : List ByteArray
  lines : List (List ByteArray)
  directory : (roots src.size anyFormat).run.run src = .ok root
  scan : DynamicRows.scan root.f (root.named.file.bytes src) = .ok rows
  poolRead : (pools root (key rows)).run.run src = .ok tables
  nameRead : names tables rows = some lines

private theorem some_read {x : Except String α} (h : x.toOption = some y) : x = .ok y := by cases x <;> simp_all [Except.toOption]

def original? (src : ByteArray) (anyFormat := false) : Option (Original src anyFormat) := do
  let ⟨g,hg⟩ ← ((roots src.size anyFormat).run.run src).toOption.attach
  let ⟨rs,hr⟩ ← (DynamicRows.scan g.f (g.named.file.bytes src)).toOption.attach
  let ⟨ts,ht⟩ ← ((pools g (key rs)).run.run src).toOption.attach
  let ⟨ns,hn⟩ ← (names ts rs).attach
  return ⟨g,rs,ts,ns,some_read hg,some_read hr,some_read ht,hn⟩

def observe (src : ByteArray) : Option Observation :=
  (original? src).map fun o => (o.rows,o.lines)

theorem Original.selected (o : Original src anyFormat) : original? src anyFormat = some o := by
  cases o with | mk root rows tables lines hr hs hp hn => simp [original?,Option.attach,hr,hs,hp,hn,Except.toOption]

theorem Original.observed (o : Original src) : observe src = some (o.rows,o.lines) := by
  rw [observe,o.selected]; rfl

def Original.routing (o : Original src anyFormat) :=
  (roots src.size anyFormat).run.spans src ++ (pools o.root (key o.rows)).run.spans src

/-- Original protected file origins and startup locations. The effective PHT mapping
    and every foreign declared section, including both symbol tables, stay fixed. -/
def subscribers? (src : ByteArray) (g : Roots) (old : List Row) (targets : List Area) : Option (List Area) := do
  let objects ← ((PoolUses.objectsAt (some g.named) true targets src.size g.programs g.sections g.f old).run.run src).toOption
  let relocs ← RelocationTargets.protect? src g.f g.machine g.programs old g.runtime
  return relocs ++ objects.flatMap (fun (_,reads) => reads.map Prod.fst)

def licensesStartup? (src : ByteArray) (g : Roots) (old new : List Row) (subscribers : List Area) (legacyNotes := true)
    (processorTag : Nat → Bool := fun _ => false) : Option (List Area) := do
  guard (old.all fun (tag,_) => tag ≤ 30 || [32,33,35,36,37,0x6ffffef5,0x6ffffefa,0x6ffffefb,0x6ffffefc,
    0x6ffffff0,0x6ffffff9,0x6ffffffa,0x6ffffffb,0x6ffffffc,0x6ffffffd,0x6ffffffe,0x6fffffff,0x7ffffffd,0x7fffffff].contains tag || processorTag tag)
  if legacyNotes then
    let cache ← (ResolutionNote.inspect src).toOption
    guard (cache.named.isNone && cache.runtime.isEmpty)
  let sections := (g.sections.toList.filter fun s => s.base != g.named.base && s.kind != 8).map (·.file)
  let aliases := (g.programs.toList.filter fun p => if p.kind == 1 then
    !(Area.mk p.va p.extent).covers ⟨g.runtime.va,g.runtime.file.len⟩ else ![2,0x6474e552].contains p.kind).map (·.file)
  let retained := subscribers ++ sections ++ aliases
  let privateSlot := fun off => retained.all (!·.overlaps ⟨g.named.file.pos+off,g.f.width⟩)
  let writable := fun off => g.pages.contains 4096 && g.pages.all (fun n => filePagesWith g.programs n
    (fun flags => flags &&& 2 != 0) (g.named.file.pos+off) (g.runtime.va+off) g.f.width)
  let _ ← (DynamicStartup.permission old new (some g.runtime) g.machine g.f.width privateSlot writable).toOption
  return retained

def protected? (src : ByteArray) (g : Roots) (old new : List Row) (unmarked := true) : Option (List Area) := do
  licensesStartup? src g old new (← subscribers? src g old [g.named.file]) unmarked

def Original.support? (o : Original src) (after : List Row) (raw : ByteArray) (unmarked := true) :=
  if raw == o.root.named.file.bytes src then some [] else protected? src o.root o.rows after unmarked

private abbrev Original.write (o : Original src anyFormat) (raw : ByteArray) : Writes := [(o.root.named.file.pos,raw)]

def licensed (o : Original src anyFormat) (raw : ByteArray) (extra : List Area) : Bool :=
  let held := o.routing ++ extra
  raw.size == o.root.named.file.len && o.root.named.file.stop ≤ src.size &&
    held.all (·.stop ≤ src.size) && preserves src held (o.write raw)

structure FilePlan (src : ByteArray) (unmarked := true) where
  input : Original src
  raw : ByteArray
  after : List Row
  encoded : DynamicRows.scan input.root.f raw = .ok after
  samePools : key after = key input.rows
  lines : List (List ByteArray)
  namesAfter : names input.tables after = some lines
  extra : List Area
  externalReads : input.support? after raw unmarked = some extra
  frame : licensed input raw extra

def FilePlan.output (p : FilePlan src unmarked) := emit src (p.input.write p.raw)

/-- Full-file transport of a source-derived row table. Both selectors reacquire
    their directories, the strict scan stops on the emitted NULL, and the string
    tables are independently fetched through the retained source coordinates. -/
theorem Original.captureRows (o : Original src anyFormat) (raw : ByteArray) (after : List Row)
    (encoded : DynamicRows.scan o.root.f raw = .ok after) (samePools : key after = key o.rows)
    (lines : List (List ByteArray)) (namesAfter : names o.tables after = some lines)
    (extra : List Area) (framePaid : licensed o raw extra) :
    let out := emit src (o.write raw)
    out.size = src.size ∧ (∃ fresh : Original out anyFormat, fresh.root = o.root ∧
      fresh.rows = after ∧ fresh.tables = o.tables ∧ fresh.lines = lines) ∧
    ∀ a ∈ o.routing ++ extra, a.bytes out = a.bytes src := by
  obtain ⟨⟨⟨width,room⟩,bounds⟩,frame⟩ := (by simpa only [licensed,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] using framePaid :
      ((raw.size = o.root.named.file.len ∧ o.root.named.file.stop ≤ src.size) ∧
      (o.routing ++ extra).all (fun a => decide (a.stop ≤ src.size))) ∧ preserves src _ _)
  have kept : ∀ a ∈ o.routing ++ extra, a.bytes (emit src (o.write raw)) = a.bytes src := fun a m =>
    OldStorage.emit_keeps _ _ _ _ frame m (of_decide_eq_true (List.all_eq_true.mp bounds a m))
  let a := o.root.named.file
  obtain ⟨pre,original,post,start,oldSize,source,written⟩ := splitWrite src raw a.pos (by simpa [a,width,Area.stop] using room)
  change pre ++ raw ++ post = (emit src (o.write raw)) at written
  have size : (emit src (o.write raw)).size = src.size := (congrArg ByteArray.size written).symm.trans (by simpa [oldSize] using congrArg ByteArray.size source)
  have payload : a.bytes (emit src (o.write raw)) = raw := by
    rw [← written,Area.bytes]; simp [Area.stop,a,← start,← width,ByteArray.extract_append,ByteArray.extract_eq_empty_iff.mpr (Nat.min_le_right (pre.size+raw.size) pre.size)]
  have dirEq := (roots src.size anyFormat).run.locality src (emit src (o.write raw)) fun a m => kept a (List.mem_append_left _ (List.mem_append_left _ m))
  have poolEq := (pools o.root (key o.rows)).run.locality src (emit src (o.write raw)) fun a m => kept a (List.mem_append_left _ (List.mem_append_right _ m))
  refine ⟨size,⟨⟨o.root,after,o.tables,lines,?_,?_,?_,namesAfter⟩,rfl,rfl,rfl,rfl⟩,kept⟩
  · rw [size,dirEq,o.directory]
  · simpa only [show o.root.named.file.bytes (emit src (o.write raw)) = raw from payload] using encoded
  · rw [samePools,poolEq,o.poolRead]

theorem FilePlan.capture (p : FilePlan src unmarked) :
    p.output.size = src.size ∧ (∃ fresh : Original p.output, fresh.root = p.input.root ∧
      fresh.rows = p.after ∧ fresh.tables = p.input.tables ∧ fresh.lines = p.lines) ∧
    ∀ a ∈ p.input.routing ++ p.extra, a.bytes p.output = a.bytes src :=
  p.input.captureRows p.raw p.after p.encoded p.samePools p.lines p.namesAfter p.extra p.frame

theorem FilePlan.realizes (p : FilePlan src unmarked) :
    p.output.size = src.size ∧ observe src = some (p.input.rows,p.input.lines) ∧
    observe p.output = some (p.after,p.lines) ∧
    ∀ a ∈ p.input.routing ++ p.extra, a.bytes p.output = a.bytes src := by
  obtain ⟨size,⟨fresh,_,hs,_,hn⟩,kept⟩ := p.capture
  exact ⟨size,p.input.observed,by simpa only [hs,hn] using fresh.observed,kept⟩

inductive Filter where
  | needed (unwanted : List ByteArray)
  | paths

def Filter.vote (rule : Filter) (tables : List ByteArray) (r : Row) : Option Bool :=
  match rule with
  | .needed ns => keep tables ns r
  | .paths => some (!(r.1 == 15 || r.1 == 29))

def Filter.lines (rule : Filter) (ns : List (List ByteArray)) :=
  match rule with
  | .needed us => filteredLines ns us
  | .paths => ns

private theorem Filter.names {f : Format} {old new : List Row} {b c : ByteArray} {ts ns : List _} (rule : Filter)
    (start : DynamicRows.scan f b = .ok old) (finish : DynamicRows.scan f c = .ok new)
    (names : Removal.names ts old = some ns) (votes : DynamicRows.accepts old (rule.vote ts))
    (rows : new.dropLast = old.dropLast.filter (fun r => rule.vote ts r == some true)) :
    key new = key old ∧ Removal.names ts new = some (rule.lines ns) := by
  cases rule with
  | needed us => exact selected_names start finish names votes rows
  | paths =>
    obtain ⟨xs,t,rfl,_⟩ := Dynamic.scanned start
    obtain ⟨ys,u,rfl,_⟩ := Dynamic.scanned finish
    simp only [List.dropLast_concat] at rows
    subst ys
    have kept : NeededRead.values (xs.filter (fun r => Filter.paths.vote ts r == some true)) 1 = NeededRead.values xs 1 := by
      unfold NeededRead.values
      rw [List.filterMap_filter]
      congr 1
      funext r
      by_cases tag : r.1 = 1 <;> simp [vote,tag]
    constructor
    · simp only [key,List.filter_append,List.filter_filter]
      congr 1
      apply congrArg (List.filter · xs)
      funext r
      by_cases tag : r.1 = 5 ∨ r.1 = 10
      · rcases tag with h | h <;> simp [h,Filter.vote]
      · simp_all
    · simp [NeededRead.values] at kept
      simpa [Removal.names,roleNames,Filter.lines,NeededRead.values,kept] using names

structure FilterResult (src : ByteArray) (rule : Filter) extends FilePlan src where
  filtered : after.dropLast = input.rows.dropLast.filter (fun r => rule.vote input.tables r == some true)
  wanted : lines = rule.lines input.lines

abbrev Result (src : ByteArray) (unwanted : List ByteArray) := FilterResult src (.needed unwanted)

/-- Qualify a proposed stable-size table encoding from its original consumers. -/
def Original.place? (o : Original src) (after : List Row) (raw : ByteArray)
    (encoded : DynamicRows.scan o.root.f raw = .ok after) (desired : List (List ByteArray))
    (keys : key after = key o.rows) (reads : names o.tables after = some desired) (unmarked := true) :
    Option {p : FilePlan src unmarked // p.input = o ∧ p.after = after ∧ p.lines = desired ∧ p.raw = raw} := do
  let ⟨extra,allowed⟩ ← (o.support? after raw unmarked).attach
  if checked : licensed o raw extra then
    return ⟨⟨o,raw,after,encoded,keys,desired,reads,extra,allowed,checked⟩,rfl,rfl,rfl,rfl⟩
  else none

def filterPlan? (src : ByteArray) (rule : Filter) : Option (FilterResult src rule) := do
  let o ← original? src
  let ⟨p,built⟩ ← (DynamicRows.select? o.root.f (o.root.named.file.bytes src) (rule.vote o.tables) o.rows).attach
  have ⟨encoded,_,filtered⟩ := DynamicRows.select_reads o.scan built
  have total := (DynamicRows.select_iff (f := o.root.f) (table := o.root.named.file.bytes src)
    (keep := rule.vote o.tables) (xs := o.rows)).mp (Option.isSome_of_eq_some built)
  have facts := rule.names o.scan encoded o.nameRead total filtered
  let ⟨file,input,after,lines,_⟩ ← o.place? p.after p.bytes encoded (rule.lines o.lines) facts.1 facts.2
  return ⟨file,by simpa only [input,after] using filtered,by simpa only [input] using lines⟩

def Original.filterImage (o : Original src) (rule : Filter) :=
  DynamicRows.image o.root.f (o.root.named.file.bytes src) o.rows
    (o.rows.dropLast.filter fun r => rule.vote o.tables r == some true)

/-- The original names agree on each retain/remove decision, and the resulting
    row bytes agree with every protected original extent and startup effect. -/
def FilterSource (src : ByteArray) (rule : Filter) := ∃ o, original? src = some o ∧
  DynamicRows.accepts o.rows (rule.vote o.tables) ∧ ∃ extra,
    o.support? (o.filterImage rule).after (o.filterImage rule).bytes = some extra ∧ licensed o (o.filterImage rule).bytes extra

def filter? (src : ByteArray) (rule : Filter) :=
  (filterPlan? src rule).map fun p => if p.after == p.input.rows then src else p.output

theorem FilterSource.plan (h : FilterSource src rule) :
    ∃ p, filterPlan? src rule = some p ∧ p.raw = (p.input.filterImage rule).bytes := by
  obtain ⟨o,input,votes,extra,support,bytes⟩ := h
  have table : DynamicRows.select? _ (o.root.named.file.bytes src) _ _ = some (o.filterImage rule) :=
    DynamicRows.select_of_accepts votes
  simp [filterPlan?,Original.place?,input,table,support,bytes,Option.attach]

theorem FilterSource.realizes (h : FilterSource src rule) : ∃ (p : FilterResult src rule) (out : ByteArray),
    filter? src rule = some out ∧ out.size = src.size ∧
    observe src = some (p.input.rows,p.input.lines) ∧ observe out = some (p.after,rule.lines p.input.lines) ∧
    p.after.dropLast = p.input.rows.dropLast.filter (fun r => rule.vote p.input.tables r == some true) ∧
    (p.after = p.input.rows → out = src) ∧ ∀ a ∈ p.input.routing ++ p.extra, a.bytes out = a.bytes src := by
  obtain ⟨p,selected,_⟩ := h.plan
  obtain ⟨size,old,new,frame⟩ := p.toFilePlan.realizes
  by_cases unchanged : p.after = p.input.rows
  · have lines := Option.some.inj (p.input.nameRead.symm.trans (unchanged ▸ p.namesAfter))
    exact ⟨p,src,by simp [filter?,selected,unchanged],rfl,old,by simpa only [unchanged,← p.wanted,← lines] using old,
      p.filtered,fun _ => rfl,fun _ _ => rfl⟩
  · exact ⟨p,p.output,by simp [filter?,selected,unchanged],size,old,by simpa only [← p.wanted] using new,
      p.filtered,fun h => (unchanged h).elim,frame⟩

abbrev Original.image (o : Original src) (unwanted : List ByteArray) := o.filterImage (.needed unwanted)
abbrev Source (src : ByteArray) (unwanted : List ByteArray) := FilterSource src (.needed unwanted)
abbrev qualify? (src : ByteArray) (unwanted : List ByteArray) := filterPlan? src (.needed unwanted)
abbrev edit? (src : ByteArray) (unwanted : List ByteArray) := filter? src (.needed unwanted)
abbrev realizes (h : Source src unwanted) := FilterSource.realizes h

end ElfTheory.Removal
