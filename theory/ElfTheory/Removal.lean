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
def roots (size : Nat) : Reading Roots := do
  let head ← fetch ⟨0,64⟩
  unless editFormat head do throw "requires ELF64 little endian"
  let f := format head
  let ps ← LinkedOwners.entriesAt head size true
  let ss ← LinkedOwners.entriesAt head size false
  let labels ← liftExcept (Section.stringTable head ss)
  let scope : Section.Scope := (ss,← fetch labels.file)
  let named ← liftExcept (Dynamic.namedIn scope ".dynamic")
  let strings ← liftExcept (Dynamic.namedIn scope ".dynstr")
  let some linked := ss[named.info]? | throw "unavailable sh_link"
  let rt ← single (ps.toList.filter (·.kind == 2))
  let pages := pageSizes.filter (compatible ps)
  unless named.kind == 6 && strings.kind == 3 && linked.kind == 3 && named.file == rt.file &&
      named.va == rt.va && rt.file.pos % 8 == 0 && rt.file.len % 16 == 0 && rt.file.len ≤ rt.extent &&
      (← NeededRead.mapped ps rt.va rt.file.len pages) == rt.file do throw "named and loaded DYNAMIC disagree"
  return ⟨f,← liftExcept (f.read head 18 2),ps,ss,rt,named,strings.file,linked.file,pages⟩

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
structure Original (src : ByteArray) where
  root : Roots
  rows : List Row
  tables : List ByteArray
  lines : List (List ByteArray)
  directory : (roots src.size).run.run src = .ok root
  scan : DynamicRows.scan root.f (root.named.file.bytes src) = .ok rows
  poolRead : (pools root (key rows)).run.run src = .ok tables
  nameRead : names tables rows = some lines

private theorem some_read {x : Except String α} (h : x.toOption = some y) : x = .ok y := by cases x <;> simp_all [Except.toOption]

def original? (src : ByteArray) : Option (Original src) := do
  let ⟨g,hg⟩ ← ((roots src.size).run.run src).toOption.attach
  let ⟨rs,hr⟩ ← (DynamicRows.scan g.f (g.named.file.bytes src)).toOption.attach
  let ⟨ts,ht⟩ ← ((pools g (key rs)).run.run src).toOption.attach
  let ⟨ns,hn⟩ ← (names ts rs).attach
  return ⟨g,rs,ts,ns,some_read hg,some_read hr,some_read ht,hn⟩

def observe (src : ByteArray) : Option Observation :=
  (original? src).map fun o => (o.rows,o.lines)

theorem Original.selected (o : Original src) : original? src = some o := by
  cases o with | mk root rows tables lines hr hs hp hn => simp [original?,Option.attach,hr,hs,hp,hn,Except.toOption]

theorem Original.observed (o : Original src) : observe src = some (o.rows,o.lines) := by
  rw [observe,o.selected]; rfl

def Original.routing (o : Original src) :=
  (roots src.size).run.spans src ++ (pools o.root (key o.rows)).run.spans src

/-- Original protected file origins and startup locations. The effective PHT mapping
    and every foreign declared section, including both symbol tables, stay fixed. -/
def subscribers? (src : ByteArray) (g : Roots) (old : List Row) (targets : List Area) : Option (List Area) := do
  let objects ← ((PoolUses.objectsFor targets src.size g.programs g.sections g.f old).run.run src).toOption
  let relocs ← RelocationTargets.protect? src g.f g.machine g.programs old g.runtime
  return relocs ++ objects.flatMap (fun (_,reads) => reads.map Prod.fst)

def licensesStartup? (src : ByteArray) (g : Roots) (old new : List Row) (subscribers : List Area) : Option (List Area) := do
  guard (old.all fun (tag,_) => tag ≤ 30 || [32,33,35,36,37,0x6ffffef5,0x6ffffefa,0x6ffffefb,0x6ffffefc,
    0x6ffffff0,0x6ffffff9,0x6ffffffa,0x6ffffffb,0x6ffffffc,0x6ffffffd,0x6ffffffe,0x6fffffff,0x7ffffffd,0x7fffffff].contains tag)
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

def protected? (src : ByteArray) (g : Roots) (old new : List Row) : Option (List Area) := do
  licensesStartup? src g old new (← subscribers? src g old [g.named.file])

def Original.support? (o : Original src) (after : List Row) (raw : ByteArray) :=
  if raw == o.root.named.file.bytes src then some [] else protected? src o.root o.rows after

private abbrev Original.write (o : Original src) (raw : ByteArray) : Writes := [(o.root.named.file.pos,raw)]

def licensed (o : Original src) (raw : ByteArray) (extra : List Area) : Bool :=
  let held := o.routing ++ extra
  raw.size == o.root.named.file.len && o.root.named.file.stop ≤ src.size &&
    held.all (·.stop ≤ src.size) && preserves src held (o.write raw)

structure FilePlan (src : ByteArray) where
  input : Original src
  raw : ByteArray
  after : List Row
  encoded : DynamicRows.scan input.root.f raw = .ok after
  samePools : key after = key input.rows
  lines : List (List ByteArray)
  namesAfter : names input.tables after = some lines
  extra : List Area
  externalReads : input.support? after raw = some extra
  frame : licensed input raw extra

def FilePlan.output (p : FilePlan src) := emit src (p.input.write p.raw)

/-- Full-file transport of a source-derived row table. Both selectors reacquire
    their directories, the strict scan stops on the emitted NULL, and the string
    tables are independently fetched through the retained source coordinates. -/
theorem FilePlan.capture (p : FilePlan src) :
    p.output.size = src.size ∧ (∃ fresh : Original p.output, fresh.root = p.input.root ∧
      fresh.rows = p.after ∧ fresh.tables = p.input.tables ∧ fresh.lines = p.lines) ∧
    ∀ a ∈ p.input.routing ++ p.extra, a.bytes p.output = a.bytes src := by
  obtain ⟨⟨⟨width,room⟩,bounds⟩,frame⟩ := (by simpa only [licensed,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] using p.frame :
      ((p.raw.size = p.input.root.named.file.len ∧ p.input.root.named.file.stop ≤ src.size) ∧
      (p.input.routing ++ p.extra).all (fun a => decide (a.stop ≤ src.size))) ∧ preserves src _ _)
  have kept : ∀ a ∈ p.input.routing ++ p.extra, a.bytes p.output = a.bytes src := fun a m =>
    OldStorage.emit_keeps _ _ _ _ frame m (of_decide_eq_true (List.all_eq_true.mp bounds a m))
  let a := p.input.root.named.file
  obtain ⟨pre,original,post,start,oldSize,source,written⟩ := splitWrite src p.raw a.pos (by simpa [a,width,Area.stop] using room)
  change pre ++ p.raw ++ post = p.output at written
  have size : p.output.size = src.size := (congrArg ByteArray.size written).symm.trans (by simpa [oldSize] using congrArg ByteArray.size source)
  have payload : a.bytes p.output = p.raw := by
    rw [← written,Area.bytes]; simp [Area.stop,a,← start,← width,ByteArray.extract_append,ByteArray.extract_eq_empty_iff.mpr (Nat.min_le_right (pre.size+p.raw.size) pre.size)]
  have dirEq := (roots src.size).run.locality src p.output fun a m => kept a (List.mem_append_left _ (List.mem_append_left _ m))
  have poolEq := (pools p.input.root (key p.input.rows)).run.locality src p.output fun a m => kept a (List.mem_append_left _ (List.mem_append_right _ m))
  refine ⟨size,⟨⟨p.input.root,p.after,p.input.tables,p.lines,?_,?_,?_,p.namesAfter⟩,rfl,rfl,rfl,rfl⟩,kept⟩
  · rw [size,dirEq,p.input.directory]
  · simpa only [show p.input.root.named.file.bytes p.output = p.raw from payload] using p.encoded
  · rw [p.samePools,poolEq,p.input.poolRead]

theorem FilePlan.realizes (p : FilePlan src) :
    p.output.size = src.size ∧ observe src = some (p.input.rows,p.input.lines) ∧
    observe p.output = some (p.after,p.lines) ∧
    ∀ a ∈ p.input.routing ++ p.extra, a.bytes p.output = a.bytes src := by
  obtain ⟨size,⟨fresh,_,hs,_,hn⟩,kept⟩ := p.capture
  exact ⟨size,p.input.observed,by simpa only [hs,hn] using fresh.observed,kept⟩

structure Result (src : ByteArray) (unwanted : List ByteArray) extends FilePlan src where
  filtered : after.dropLast = input.rows.dropLast.filter (fun r => keep input.tables unwanted r == some true)
  wanted : lines = filteredLines input.lines unwanted

/-- Qualify a proposed stable-size table encoding from its original consumers. -/
def Original.place? (o : Original src) (after : List Row) (raw : ByteArray)
    (encoded : DynamicRows.scan o.root.f raw = .ok after) (desired : List (List ByteArray))
    (keys : key after = key o.rows) (reads : names o.tables after = some desired) :
    Option {p : FilePlan src // p.input = o ∧ p.after = after ∧ p.lines = desired ∧ p.raw = raw} := do
  let ⟨extra,allowed⟩ ← (o.support? after raw).attach
  if checked : licensed o raw extra then
    return ⟨⟨o,raw,after,encoded,keys,desired,reads,extra,allowed,checked⟩,rfl,rfl,rfl,rfl⟩
  else none

def qualify? (src : ByteArray) (unwanted : List ByteArray) : Option (Result src unwanted) := do
  let o ← original? src
  let ⟨p,built⟩ ← (DynamicRows.select? o.root.f (o.root.named.file.bytes src) (keep o.tables unwanted) o.rows).attach
  have ⟨encoded,_,filtered⟩ := DynamicRows.select_reads o.scan built
  have total := (DynamicRows.select_iff (f := o.root.f) (table := o.root.named.file.bytes src)
    (keep := keep o.tables unwanted) (xs := o.rows)).mp (Option.isSome_of_eq_some built)
  have facts := selected_names o.scan encoded o.nameRead total filtered
  let ⟨file,input,after,lines,_⟩ ← o.place? p.after p.bytes encoded (filteredLines o.lines unwanted) facts.1 facts.2
  return ⟨file,by simpa only [input,after] using filtered,by simpa only [input] using lines⟩

def Original.image (o : Original src) (unwanted : List ByteArray) :=
  DynamicRows.image o.root.f (o.root.named.file.bytes src) o.rows
    (o.rows.dropLast.filter fun r => keep o.tables unwanted r == some true)

/-- The original names agree on each retain/remove decision, and the resulting
    row bytes agree with every protected original extent and startup effect. -/
def Source (src : ByteArray) (unwanted : List ByteArray) := ∃ o, original? src = some o ∧
  DynamicRows.accepts o.rows (keep o.tables unwanted) ∧ ∃ extra,
    o.support? (o.image unwanted).after (o.image unwanted).bytes = some extra ∧ licensed o (o.image unwanted).bytes extra

def edit? (src : ByteArray) (unwanted : List ByteArray) :=
  (qualify? src unwanted).map fun p => if p.after == p.input.rows then src else p.output

private theorem qualifies (h : Source src unwanted) : (qualify? src unwanted).isSome := by
  obtain ⟨o,input,votes,extra,support,bytes⟩ := h
  have table : DynamicRows.select? _ (o.root.named.file.bytes src) _ _ = some (o.image unwanted) :=
    DynamicRows.select_of_accepts votes
  simp [qualify?,Original.place?,input,table,support,bytes,Option.attach]

theorem realizes (h : Source src unwanted) : ∃ (p : Result src unwanted) (out : ByteArray),
    edit? src unwanted = some out ∧ out.size = src.size ∧
    observe src = some (p.input.rows,p.input.lines) ∧ observe out = some (p.after, filteredLines p.input.lines unwanted) ∧
    p.after.dropLast = p.input.rows.dropLast.filter (fun r => keep p.input.tables unwanted r == some true) ∧
    (p.after = p.input.rows → out = src) ∧ ∀ a ∈ p.input.routing ++ p.extra, a.bytes out = a.bytes src := by
  obtain ⟨p,selected⟩ := Option.isSome_iff_exists.mp (qualifies h)
  obtain ⟨size,old,new,frame⟩ := p.toFilePlan.realizes
  by_cases unchanged : p.after = p.input.rows
  · have lines := Option.some.inj (p.input.nameRead.symm.trans (unchanged ▸ p.namesAfter))
    exact ⟨p,src,by simp [edit?,selected,unchanged],rfl,old,by simpa only [unchanged,← p.wanted,← lines] using old,
      p.filtered,fun _ => rfl,fun _ _ => rfl⟩
  · exact ⟨p,p.output,by simp [edit?,selected,unchanged],size,old,by simpa only [← p.wanted] using new,
      p.filtered,fun h => (unchanged h).elim,frame⟩

end ElfTheory.Removal
