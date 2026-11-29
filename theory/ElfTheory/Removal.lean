import ElfTheory.DynamicRows
import ElfTheory.LoadMapping
import ElfTheory.RemovalNames
import ElfTheory.PoolUses
import ElfTheory.RelocationTargets
import Editor.DynamicStartup
import Editor.Frame
import Editor.Window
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

/-- Interpret a virtual-address reading at the original effective LOADs. Each field
    must be file-backed in every enrolled page world, including reads across records. -/
private def atLoad (size : Nat) (ps : Array Entry) (page : Nat) : Query (Except String α) → Reading α
  | .done r => liftExcept r
  | .bytes a k => do
    let some pieces := LoadMapping.originalAreas? size ps [page] [a] | throw "unbacked runtime version field"
    let b ← pieces.foldlM (fun b p => (b ++ ·) <$> fetch p) ByteArray.empty
    atLoad size ps page (k b)

inductive VersionDemand where
  | owner (provider : ByteArray)
  | version (name : ByteArray) (hash : Nat) (weak : Bool) (other : Nat)
deriving DecidableEq

/-- Ordered owners and auxiliary requirements. GNU ld.so follows the successor
    links. The bounded domain also requires those links to agree with the counts. -/
def Original.requirements (o : Original src) (rows : List Row) : Reading (List (Nat × List VersionDemand)) := do
  let vs := NeededRead.values rows
  if (vs 0x6ffffffe).isEmpty then return []
  let va ← single (vs 0x6ffffffe)
  let count ← single (vs 0x6fffffff)
  unless count ≤ src.size / 16 do throw "invalid runtime version count"
  let f := o.root.f
  let pool := o.tables.getLastD .empty
  let demand : Reading (List VersionDemand) := do
    let words ← Editor.Versions.wordQuery f f.limit va (f.limit-va) count false
    words.mapM fun (owner,word,index) => do
      let name ← liftExcept (Editor.StringPool.lookup pool index)
      if owner then return .owner name
      return .version name (← field f (word-8) 4) ((← field f (word-4) 2) &&& 2 != 0)
        (← field f (word-2) 2)
  o.root.pages.mapM fun page => return (page,← atLoad src.size o.root.programs page demand.run)

def runtimeVersions? (src : ByteArray) := do
  let o ← original? src
  (o.requirements o.rows).run.run src |>.toOption

/-- The original query and the query following the chosen rows see the same
    version requirements. Equivalent spellings may use different indices. -/
def Original.versionsAllow (o : Original src) (p : DynamicRows.Plan) : Bool :=
  p.bytes == o.root.named.file.bytes src || ((o.requirements o.rows).run.run src).toOption.any fun old =>
    ((o.requirements p.after).run.run (View.schedule src (o.write p.bytes))).toOption == some old

theorem Original.requirements_sameRoots (o : Original src) (new : List Row)
    (addr : NeededRead.values new 0x6ffffffe = NeededRead.values o.rows 0x6ffffffe)
    (count : NeededRead.values new 0x6fffffff = NeededRead.values o.rows 0x6fffffff) :
    o.requirements new = o.requirements o.rows := by
  simp only [Original.requirements,addr,count]

/-- Equivalent GNU roots may follow different original bytes. Only the second
    query's reached fields must survive the write for it to transport. -/
theorem Original.versionsAllow_of_original (o : Original src) (p : DynamicRows.Plan)
    (old : (o.requirements o.rows).run.run src = .ok ds)
    (new : (o.requirements p.after).run.run src = .ok ds)
    (paid : preserves src ((o.requirements p.after).run.spans src) (o.write p.bytes))
    (bounds : ∀ a ∈ (o.requirements p.after).run.spans src, a.stop ≤ src.size) : o.versionsAllow p = true := by
  have kept := (o.requirements p.after).run.locality src (emit src (o.write p.bytes)) fun a h =>
    OldStorage.emit_keeps _ _ _ _ paid h (bounds a h)
  simp [Original.versionsAllow,View.schedule_eq,old,kept.trans new,Except.toOption]

theorem Original.versionsAllow_of_frame (o : Original src) (p : DynamicRows.Plan)
    (sameRoots : o.requirements p.after = o.requirements o.rows)
    (read : (o.requirements o.rows).run.run src = .ok old)
    (paid : preserves src ((o.requirements o.rows).run.spans src) (o.write p.bytes))
    (bound : ∀ a ∈ (o.requirements o.rows).run.spans src, a.stop ≤ src.size) : o.versionsAllow p = true :=
  o.versionsAllow_of_original p read (sameRoots ▸ read) (sameRoots ▸ paid) (sameRoots ▸ bound)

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
  have fit : a.pos+raw.size ≤ src.size := by simpa only [a,width,Area.stop] using room
  obtain ⟨payload,size⟩ := OldStorage.copy_window src raw a.pos
  simp only [Nat.min_eq_left (show a.pos ≤ src.size by omega),Nat.max_eq_left fit] at payload size
  change (emit src (o.write raw)).size = src.size at size
  have atRow : a.bytes (emit src (o.write raw)) = raw := by
    change (raw.copySlice 0 src a.pos raw.size).extract a.pos (a.pos+a.len) = raw
    simpa only [a,← width] using payload
  have dirEq := (roots src.size anyFormat).run.locality src (emit src (o.write raw)) fun a m => kept a (List.mem_append_left _ (List.mem_append_left _ m))
  have poolEq := (pools o.root (key o.rows)).run.locality src (emit src (o.write raw)) fun a m => kept a (List.mem_append_left _ (List.mem_append_right _ m))
  refine ⟨size,⟨⟨o.root,after,o.tables,lines,?_,?_,?_,namesAfter⟩,rfl,rfl,rfl,rfl⟩,kept⟩
  · rw [size,dirEq,o.directory]
  · simpa only [show o.root.named.file.bytes (emit src (o.write raw)) = raw from atRow] using encoded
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

abbrev Filter.isPath : Filter → Bool | .paths => true | _ => false

def Filter.originalMarked (rule : Filter) (ts : List ByteArray) (rows : List Row) : Option (List (List (Option Nat × ByteArray))) := do
  let old ← markedNames ts rows
  return match rule with
    | .needed us => old.map fun g => List.filter (fun (_,n) => !us.contains n) g
    | .paths => old

def Original.survivors (o : Original src) (rule : Filter) :=
  let xs := o.rows.dropLast
  compact xs (xs.map fun r => if rule.vote o.tables r == some true then some r else none)

def Original.filterImage (o : Original src) (rule : Filter) :=
  DynamicRows.image o.root.f (o.root.named.file.bytes src) o.rows (o.survivors rule)

structure FilterResult (src : ByteArray) (rule : Filter) extends FilePlan src where
  retained : otherRows false after = otherRows rule.isPath input.rows
  flags : markedNames input.tables after = rule.originalMarked input.tables input.rows
  wanted : lines = rule.lines input.lines
  versionFit : input.versionsAllow ⟨after,raw⟩

theorem FilePlan.runtime_versions_of_allow (p : FilePlan src unmarked)
    (allowed : p.input.versionsAllow ⟨p.after,p.raw⟩)
    (changed : p.raw ≠ p.input.root.named.file.bytes src) : runtimeVersions? p.output = runtimeVersions? src := by
  obtain ⟨size,⟨fresh,roots,rows,tables,_⟩,_⟩ := p.capture
  have same : fresh.requirements fresh.rows = p.input.requirements p.after := by
    simp only [Original.requirements,roots,rows,tables,size]
  simp only [Original.versionsAllow,beq_eq_false_iff_ne.mpr changed,Bool.false_or,View.schedule_eq] at allowed
  change ((p.input.requirements p.input.rows).run.run src).toOption.any
    (fun old => ((p.input.requirements p.after).run.run p.output).toOption == some old) = true at allowed
  unfold runtimeVersions?
  rw [fresh.selected,p.input.selected]
  cases h : (p.input.requirements p.input.rows).run.run src <;>
    simp_all [Except.toOption,Option.any,beq_iff_eq]

theorem FilterResult.runtime_versions (p : FilterResult src rule)
    (changed : p.raw ≠ p.input.root.named.file.bytes src) : runtimeVersions? p.output = runtimeVersions? src :=
  p.toFilePlan.runtime_versions_of_allow p.versionFit changed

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

@[simp] private theorem unchanged_root (r : Row) : redirect none r = r := by
  obtain ⟨t,x⟩ := r; simp [redirect]

/-- These are equations on the proposed rows and original string tables, before any file is written. -/
def Original.rowsOK (o : Original src) (rule : Filter) (p : DynamicRows.Plan) : Prop :=
  key p.after = key o.rows ∧ names o.tables p.after = some (rule.lines o.lines) ∧
    otherRows false p.after = otherRows rule.isPath o.rows ∧
    markedNames o.tables p.after = rule.originalMarked o.tables o.rows

instance (o : Original src) (rule : Filter) (p : DynamicRows.Plan) : Decidable (o.rowsOK rule p) := by
  unfold Original.rowsOK; infer_instance

abbrev Original.proposal (o : Original src) (rs : List Row) (to : Option Nat) :=
  DynamicRows.image o.root.f (o.root.named.file.bytes src) o.rows (rs.map (redirect to))

/-- One file constructor for both operands. Original consumers determine the
    resulting names, modifier associations and intact sequence of other occurrences. -/
def Original.assemble? (o : Original src) (rule : Filter) (rs : List Row) (to : Option Nat) : Option (FilterResult src rule) := do
  let live := rs.map (redirect to)
  let p := DynamicRows.image o.root.f (o.root.named.file.bytes src) o.rows live
  if !to.isNone then
    let old ← (o.requirements o.rows).run.run src |>.toOption
    guard (((o.requirements p.after).run.run src).toOption == some old)
  if valid : (∀ r ∈ live, DynamicRows.Fits o.root.f r) ∧ live.length ≤ o.rows.dropLast.length then
    if versions : o.versionsAllow p then
      if reads : o.rowsOK rule p then
        have wire := (DynamicRows.image_of_values o.scan valid.1 valid.2).2
        let ⟨file,input,after,lines,raw⟩ ← o.place? p.after p.bytes wire _ reads.1 reads.2.1
        return ⟨file,by simpa only [input,after] using reads.2.2.1,
          by simpa only [input,after] using reads.2.2.2,by simpa only [input] using lines,
          by simpa only [input,after,raw] using versions⟩
      else none
    else none
  else none

/-- Solve one spelling column per retained dependency. Each window of old
    dependency sites supplies a representation for the whole ordered sequence. -/
def Original.residents (o : Original src) (rule : Filter) : List (List Row) := Id.run do
  let .needed us := rule | return []
  let goals := o.tables.zip (filteredLines o.lines us)
  let count := (goals.head?.map (·.2.length)).getD 0
  if count == 0 || !goals.all (fun g => g.2.length == count) then return []
  let some owners := subscribers? src o.root o.rows [o.root.named.file] | return []
  let xs := o.rows.dropLast
  let sites := (xs.zipIdx.filter (·.1.1 == 1)).map Prod.snd
  let roster (is : List (Nat × Nat)) := compact xs (xs.zipIdx.map fun (r,j) =>
    if r.1 == 1 then (is.lookup j).map (1,·) else some r)
  return (List.range (sites.length+1-count)).filterMap fun start => do
    let chosen := (sites.drop start).take count
    let shape := roster (chosen.map (·,0))
    let places := (shape.zipIdx.filter (·.1.1 == 1)).map Prod.snd
    let indices ← places.zipIdx.mapM fun (pos,k) => Addition.resident? src (o.routing ++ owners)
      o.root.f (o.root.named.file.pos+(2*pos+1)*o.root.f.width) o.tables
      (fun t => ((goals.lookup t).getD [])[k]?.getD .empty)
    return roster (chosen.zip indices)

def filterPlan? (src : ByteArray) (rule : Filter) : Option (FilterResult src rule) := do
  let o ← original? src
  let choose (rs : List Row) := o.assemble? rule rs none <|> o.root.sections.toList.findSome? fun s =>
    if s.kind == 0x6ffffffe then o.assemble? rule rs (some s.va) else none
  choose (o.survivors rule) <|> (o.residents rule).findSome? choose

/-- Original resources for one represented order and optional GNU version root.
    Named rows, modifier associations and version demands use the original pools.
    Neither the dispatcher nor the resulting file is an input. -/
structure Grant (o : Original src) (rule : Filter) (rs : List Row) (to : Option Nat)
    (ds : List (Nat × List VersionDemand)) : Prop where
  order : rs = o.survivors rule ∨ rs ∈ o.residents rule
  root : to = none ∨ ∃ s ∈ o.root.sections.toList, s.kind == 0x6ffffffe ∧ to = some s.va
  fits : ∀ r ∈ rs.map (redirect to), DynamicRows.Fits o.root.f r
  room : rs.length ≤ o.rows.dropLast.length
  rows : o.rowsOK rule (o.proposal rs to)
  prior : (o.requirements o.rows).run.run src = .ok ds
  supplied : (o.requirements (o.proposal rs to).after).run.run src = .ok ds
  frame : preserves src ((o.requirements (o.proposal rs to).after).run.spans src) (o.write (o.proposal rs to).bytes)
  bounds : ∀ a ∈ (o.requirements (o.proposal rs to).after).run.spans src, a.stop ≤ src.size
  permissions : ∃ extra, o.support? (o.proposal rs to).after (o.proposal rs to).bytes = some extra ∧
    licensed o (o.proposal rs to).bytes extra

theorem Grant.plan {o : Original src} (g : Grant o rule rs to ds) : ∃ p, filterPlan? src rule = some p := by
  obtain ⟨extra,support,bytes⟩ := g.permissions
  have allowed := o.versionsAllow_of_original (o.proposal rs to) g.prior g.supplied g.frame g.bounds
  have available : (o.assemble? rule rs to).isSome := by
    obtain ⟨_,_,fit,len,roles,prior,supplied,_⟩ := g
    cases to <;> simp [Original.assemble?,guard,prior,supplied,Except.toOption,roles,allowed,Original.place?,support,bytes,Option.attach] <;> simpa using And.intro fit len
  let sectionAt rs (s : Entry) := if s.kind == 0x6ffffffe then o.assemble? rule rs (some s.va) else none
  let choose rs := o.assemble? rule rs none <|> o.root.sections.toList.findSome? (sectionAt rs)
  have root : (choose rs).isSome := by
    simp only [choose,Option.orElse_eq_orElse,Option.orElse_eq_or,Option.isSome_or,Bool.or_eq_true,List.findSome?_isSome_iff]
    rcases g.root with rfl|⟨s,hs,kind,rfl⟩
    · exact Or.inl available
    · exact Or.inr ⟨s,hs,by simpa [sectionAt,beq_iff_eq.mp kind] using available⟩
  apply Option.isSome_iff_exists.mp
  simp only [filterPlan?,o.selected,Option.bind_eq_bind,Option.bind]
  change (choose (o.survivors rule) <|> (o.residents rule).findSome? choose).isSome
  simp only [Option.orElse_eq_orElse,Option.orElse_eq_or,Option.isSome_or,Bool.or_eq_true,List.findSome?_isSome_iff]
  rcases g.order with rfl|m
  · exact Or.inl root
  · exact Or.inr ⟨rs,m,root⟩

def FilterSource (src : ByteArray) (rule : Filter) := ∃ o, original? src = some o ∧
  (∀ r ∈ o.survivors rule, DynamicRows.Fits o.root.f r) ∧ (o.survivors rule).length ≤ o.rows.dropLast.length ∧
  o.rowsOK rule (o.filterImage rule) ∧ o.versionsAllow (o.filterImage rule) ∧ ∃ extra,
    o.support? (o.filterImage rule).after (o.filterImage rule).bytes = some extra ∧ licensed o (o.filterImage rule).bytes extra

def filter? (src : ByteArray) (rule : Filter) :=
  (filterPlan? src rule).map fun p => if p.after == p.input.rows then src else p.output

theorem FilterSource.plan (h : FilterSource src rule) :
    ∃ p, filterPlan? src rule = some p ∧ p.raw = (p.input.filterImage rule).bytes ∧
      p.after.dropLast = p.input.survivors rule := by
  obtain ⟨o,input,fit,len,reads,versions,extra,support,bytes⟩ := h
  have one : ∃ p, o.assemble? rule (o.survivors rule) none = some p ∧ p.raw = (p.input.filterImage rule).bytes ∧
      p.after.dropLast = p.input.survivors rule := by
    have ident : redirect none = id := funext unchanged_root
    unfold Original.filterImage at versions support bytes reads
    have valid : (∀ r ∈ o.survivors rule, DynamicRows.Fits o.root.f r) ∧
        (o.survivors rule).length ≤ o.rows.dropLast.length := ⟨fit,len⟩
    simp [Original.assemble?,ident,reads,versions,Original.place?,support,bytes,Option.attach,Original.filterImage]
    simp only [DynamicRows.image]
    refine ⟨_,⟨by simpa using valid,rfl⟩,rfl,?_⟩
    simp
  obtain ⟨p,done,raw,after⟩ := one
  exact ⟨p,by simp [filterPlan?,input,done],raw,after⟩

def FilterResult.Readings (p : FilterResult src rule) (f : Original out) : Prop :=
  original? out = some f ∧ f.root = p.input.root ∧ f.rows = p.after ∧ f.tables = p.input.tables ∧
    f.lines = rule.lines p.input.lines ∧ otherRows false f.rows = otherRows rule.isPath p.input.rows ∧
    markedNames f.tables f.rows = rule.originalMarked p.input.tables p.input.rows

/-- Observations of the actual winning file, including the identity branch. -/
structure FilterResult.Published (p : FilterResult src rule) (out : ByteArray) : Prop where
  size : out.size = src.size
  fresh : ∃ f : Original out, p.Readings f
  unchanged : p.after = p.input.rows → out = src
  versions : runtimeVersions? out = runtimeVersions? src
  frame : ∀ a ∈ p.input.routing ++ p.extra, a.bytes out = a.bytes src

theorem FilterResult.publishes (p : FilterResult src rule) (win : filterPlan? src rule = some p) :
    ∃ out, filter? src rule = some out ∧ p.Published out := by
  have reads {out} (f : Original out) (root : f.root = p.input.root) (rows : f.rows = p.after)
      (tables : f.tables = p.input.tables) (names : f.lines = rule.lines p.input.lines) : p.Readings f :=
    ⟨f.selected,root,rows,tables,names,by simpa only [rows] using p.retained,by simpa only [tables,rows] using p.flags⟩
  by_cases same : p.after = p.input.rows
  · have names := Option.some.inj (p.input.nameRead.symm.trans (same ▸ p.namesAfter))
    exact ⟨src,by simp [filter?,win,same],rfl,⟨p.input,reads _ rfl same.symm rfl (names.trans p.wanted)⟩,
      fun _ => rfl,rfl,fun _ _ => rfl⟩
  · obtain ⟨size,⟨f,root,rows,tables,names⟩,frame⟩ := p.toFilePlan.capture
    have changed : p.raw ≠ p.input.root.named.file.bytes src := by
      intro eq; exact same (Except.ok.inj ((eq ▸ p.encoded).symm.trans p.input.scan))
    exact ⟨p.output,by simp [filter?,win,same],size,⟨f,reads _ root rows tables (names.trans p.wanted)⟩,
      fun h => (same h).elim,p.runtime_versions changed,frame⟩

theorem FilterSource.realizes (h : FilterSource src rule) : ∃ (p : FilterResult src rule) (out : ByteArray),
    filter? src rule = some out ∧ out.size = src.size ∧
    observe src = some (p.input.rows,p.input.lines) ∧ observe out = some (p.after,rule.lines p.input.lines) ∧
    p.after.dropLast = p.input.survivors rule ∧
    (p.after = p.input.rows → out = src) ∧ ∀ a ∈ p.input.routing ++ p.extra, a.bytes out = a.bytes src := by
  obtain ⟨p,selected,_,order⟩ := h.plan
  obtain ⟨out,win,done⟩ := p.publishes selected
  obtain ⟨f,_,_,rows,_,names,_⟩ := done.fresh
  exact ⟨p,out,win,done.size,p.input.observed,by simpa only [rows,names] using f.observed,order,done.unchanged,done.frame⟩

abbrev Original.image (o : Original src) (unwanted : List ByteArray) := o.filterImage (.needed unwanted)
abbrev Source (src : ByteArray) (unwanted : List ByteArray) := FilterSource src (.needed unwanted)
abbrev qualify? (src : ByteArray) (unwanted : List ByteArray) := filterPlan? src (.needed unwanted)
abbrev edit? (src : ByteArray) (unwanted : List ByteArray) := filter? src (.needed unwanted)
abbrev realizes (h : Source src unwanted) := FilterSource.realizes h

end ElfTheory.Removal
