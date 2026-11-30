import ElfTheory.DynamicRows
import ElfTheory.LoadMapping
import ElfTheory.FirstPathO32
import ElfTheory.PoolUses
import ElfTheory.RelocationTargets
import Editor.DynamicStartup
import Editor.Frame
import Editor.Window
import Editor.ResolutionView

namespace ElfTheory.Removal
open Editor Editor.Header Acquisition

private def single : List α → Reading α
  | [x] => pure x
  | _ => throw "absent or ambiguous ELF root"

/-- The selected physical directory may have an independent named string owner. -/
def directory (head : ByteArray) (size : Nat) : Reading Roots := do
  let f := format head
  let ps ← LinkedOwners.entriesAt head size true
  let ss ← LinkedOwners.entriesAt head size false
  let label ← LinkedOwners.label? head ss ".dynamic"
  let named ← label.elim (single (ss.toList.filter (·.kind == 6))) pure
  let strings ← if label.isSome then LinkedOwners.label? head ss ".dynstr" else pure none
  let some linked := ss[named.info]? | throw "unavailable sh_link"
  let rt ← match ps.toList.filter (·.kind == 2) with
    | [] => pure none | [r] => pure (some r) | _ => throw "ambiguous PT_DYNAMIC"
  let pages := pageSizes.filter (compatible ps)
  unless named.kind == 6 && linked.kind == 3 && strings.all (·.kind == 3) &&
      named.file.pos % f.width == 0 && named.file.len % (2*f.width) == 0 do throw "invalid section directory"
  if let some r := rt then
    let backing ← NeededRead.mapped ps r.va r.file.len pages
    unless named.va == r.va && r.file.len ≤ r.extent && backing == r.file do throw "inconsistent loaded directory"
  if h : rt.all (fun r => named.file.pos == r.file.pos && named.file.len ≤ r.file.len) then
    return ⟨f,← liftExcept (f.read head 18 2),ps,ss,rt,named,strings.map (·.file),linked.file,pages,h⟩
  throw "named and loaded DYNAMIC disagree"

def roots (size : Nat) (anyFormat := false) : Reading Roots := do
  let head ← fetch ⟨0,64⟩
  if anyFormat then liftExcept (check head)
  else unless editFormat head do throw "requires ELF64 little endian"
  let g ← directory head size
  unless anyFormat || (g.strings.isSome && g.runtime.isSome) do throw "cannot find section '.dynstr'"
  return g

/-- A representation-independent identity witness. An empty-valued PATH row
    still counts as present, and both original DYNAMIC selectors must agree. -/
def pathless? (src : ByteArray) : Option ByteArray := do
  let g ← ((roots src.size true).run.run src).toOption
  let rows ← (DynamicRows.scan g.f (g.named.file.bytes src)).toOption
  guard (rows.all fun r => r.1 != 15 && r.1 != 29)
  return src

/-- Named, linked and loader string lookups retain their own bounds and origins. -/
def pools (g : Roots) (metadata : List Nat × List Nat) : Reading (List ByteArray) := do
  let loaded ← g.runtime.mapM fun _ => do
    let va ← single metadata.1
    let size ← single metadata.2
    NeededRead.mapped g.programs va size g.pages
  (g.strings.toList ++ g.linked :: loaded.toList).mapM fun a => do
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

def observe (src : ByteArray) (anyFormat := false) : Option Observation :=
  (original? src anyFormat).map fun o => (o.rows,o.lines)

theorem Original.selected (o : Original src anyFormat) : original? src anyFormat = some o := by
  cases o with | mk root rows tables lines hr hs hp hn => simp [original?,Option.attach,hr,hs,hp,hn,Except.toOption]

/-- Re-elect the segment on this file and read up to its first DT_NULL. -/
def runtimeRows (src : ByteArray) (anyFormat := false) : Except String (Option (List Row)) := do
  let g ← (roots src.size anyFormat).run.run src
  g.runtime.mapM fun r => DynamicRows.scan g.f (r.file.bytes src)

theorem Original.runtime_rows (o : Original src anyFormat) :
    runtimeRows src anyFormat = .ok (o.root.runtime.map fun _ => o.rows) := by
  simp only [runtimeRows,o.directory,bind,Except.bind]
  cases e : o.root.runtime with
  | none => rfl
  | some r =>
    have h := o.root.contained
    simp only [e,Option.all_some,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    have same := DynamicRows.scan_contained (src := src) (pos := r.file.pos) h.2 (by simpa only [Area.bytes,Area.stop,h.1] using o.scan)
    change DynamicRows.scan o.root.f (r.file.bytes src) = .ok o.rows at same
    simp only [Option.mapM,Option.map_some,same]
    rfl

theorem Original.observed (o : Original src anyFormat) : observe src anyFormat = some (o.rows,o.lines) := by
  rw [observe,o.selected]; rfl

def Original.routing (o : Original src anyFormat) :=
  (roots src.size anyFormat).run.spans src ++ (pools o.root (key o.rows)).run.spans src

def Roots.relocations? (g : Roots) (src : ByteArray) (old : List Row) :=
  g.runtime.elim (some []) (RelocationTargets.protect? src g.f g.machine g.programs old)

/-- Original protected file origins and startup locations. The effective PHT mapping
    and every foreign declared section, including both symbol tables, stay fixed. -/
def subscribers? (src : ByteArray) (g : Roots) (old : List Row) (targets : List Area) : Option (List Area) := do
  let objects ← ((PoolUses.objectsAt (some g.named) true targets src.size g.programs g.sections g.f old).run.run src).toOption
  let relocs ← g.relocations? src old
  return relocs ++ objects.flatMap (fun (_,reads) => reads.map Prod.fst)

def licensesStartup? (src : ByteArray) (g : Roots) (old new : List Row) (subscribers : List Area) (legacyNotes := true)
    (processorTag : Nat → Bool := fun _ => false) (externalDebug := false) : Option (List Area) := do
  guard (old.all fun (tag,_) => tag ≤ 30 || [32,33,35,36,37,0x6ffffef5,0x6ffffefa,0x6ffffefb,0x6ffffefc,
    0x6ffffff0,0x6ffffff9,0x6ffffffa,0x6ffffffb,0x6ffffffc,0x6ffffffd,0x6ffffffe,0x6fffffff,0x7ffffffd,0x7fffffff].contains tag || processorTag tag)
  if legacyNotes then
    let cache ← (ResolutionNote.inspect src).toOption
    guard (cache.named.isNone && cache.runtime.isEmpty)
  let sections := (g.sections.toList.filter fun s => s.base != g.named.base && s.kind != 8).map (·.file)
  let aliases := (g.programs.toList.filter fun p => if p.kind == 1 then
    g.runtime.any (fun rt => !(Area.mk p.va p.extent).covers ⟨rt.va,rt.file.len⟩) else ![2,0x6474e552].contains p.kind).map (·.file)
  let retained := subscribers ++ sections ++ aliases
  let privateSlot := fun off => retained.all (!·.overlaps ⟨g.named.file.pos+off,g.f.width⟩)
  let writable := fun off => g.pages.contains 4096 && g.pages.all (fun n => filePagesWith g.programs n
    (fun flags => flags &&& 2 != 0) (g.named.file.pos+off) (g.named.va+off) g.f.width)
  let _ ← (DynamicStartup.permission old new g.runtime g.machine g.f.width privateSlot writable externalDebug).toOption
  return retained

/-- The dependency form of DT_POSFLAG_1. A symbol-information table can name the
    original DYNAMIC ordinal independently of its modifier and dependency. -/
private def dependencyMods (rows : List Row) :=
  (rows.zip rows.tail).all fun (r,s) =>
    r.1 != 0x6ffffdfd || (r.2 < 8 && s.1 == 1)

private def deletionSupport? (src : ByteArray) (g : Roots) (old : List Row) (targets : List Area) :=
  if g.machine == 8 then FirstPathO32.support? src g old g.programs targets
  else (fun reads => (reads,[])) <$> subscribers? src g old targets

/-- Interpret at the old ordinals, or encode at the final ordinals. -/
private def addressRows (f : Format) (machine va : Nat) (inverse : Bool) (rows : List Row) :=
  if machine != 8 then rows else rows.mapIdx fun i r =>
    let a := BitVec.ofNat (8*f.width) (va+2*f.width*i)
    FixedDebug.shift f true (if inverse then -a else a) r

def Roots.addressed (g : Roots) := addressRows g.f g.machine g.named.va

def protected? (src : ByteArray) (g : Roots) (old new : List Row) (unmarked := true) (positioned := false) : Option (List Area) := do
  let (held,destinations) ← if positioned then deletionSupport? src g old [g.named.file]
    else (fun areas => (areas,[])) <$> subscribers? src g old [g.named.file]
  let mips := positioned && g.machine == 8
  let cells := fun rs => (g.addressed false rs).filter fun r => [0x70000016,0x70000035].contains r.1
  guard (!mips || cells old == cells new)
  let external := mips && old.any (·.1 == 0x70000016) && (cells old).all (fun r => destinations.contains ⟨r.2,4⟩)
  licensesStartup? src g old new held unmarked
    (fun t => positioned && ([0x6ffffdfe,0x6ffffdff,0x6ffffeff].contains t || (t == 0x6ffffdfd && dependencyMods old)
      || (mips && Dynamic.Linkage.o32Tag t))) external

def Original.support? (o : Original src anyFormat) (after : List Row) (raw : ByteArray) (unmarked := true) (positioned := false) :=
  if raw == o.root.named.file.bytes src then some [] else protected? src o.root o.rows after unmarked positioned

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

/-- Information needed to interpret an original or freshly published directory. -/
abbrev DirectoryReading (α : Type) := Nat → Roots → List ByteArray → List Row → Reading α
def Original.query (o : Original src anyFormat) (r : DirectoryReading α) := r src.size o.root o.tables

structure Association where
  flags : Nat
  target : Nat ⊕ (Nat × ByteArray)
  positional : Option Nat
deriving DecidableEq

/-- Interpret a symbol's fixed ordinal and flags in its own dependency directory.
    Reserved entries have no directory or string operand. -/
private abbrev NameUse := Option (Nat × ByteArray)
private def infoTable (see : Association → NameUse → α) (f : Format) (limit : Nat) (table : Area)
    (row : Nat → Reading (Nat × Reading Nat × Nat)) (pool : Reading ByteArray) (sectionView := false) : Reading (List α) := do
  unless table.len ≥ 4 && table.len ≤ limit && table.len % 4 == 0 && table.stop ≤ f.limit do throw "invalid syminfo extent"
  unless (← field f table.pos 2) == 1 do throw "unsupported syminfo version"
  (List.range (table.len/4-1)).mapM fun j => do
    let atWord := table.pos+4*(j+1)
    let i ← field f atWord 2
    let flags ← field f (atWord+2) 2
    if i ≥ 0xff00 || (i == 0 && flags == 0) then return see ⟨flags,.inl i,none⟩ none
    let (tag,operand,pos) ← row i
    let index ← operand
    let expected := if flags &&& 2 != 0 then some 0x6000000f else if flags &&& 64 != 0 then some 0x6000000d
      else if flags &&& 25 != 0 then some 1 else none
    unless expected.all (· == tag) && (sectionView || expected.isSome) do throw "unsupported syminfo association"
    let named := [1,14,15,29,0x6ffffefa,0x6ffffefb,0x7ffffffe,0x6ffffefc,0x6000000d,0x6000000f,0x7fffffff,0x7ffffffd]
    let (name,owner) ← if named.contains tag then do
      let t ← pool
      pure (← liftExcept (Editor.StringPool.lookup t index),if tag == 1 then some (pos,t) else none)
      else pure (.empty,none)
    let positional ← if tag == 1 && i > 0 then do
      let (prior,value,_) ← row (i-1)
      if prior == 0x6ffffdfd then some <$> value else pure none
      else pure none
    return see ⟨flags,.inr (expected.getD 0,name),positional⟩ owner

/-- The section reader's sh_info selects its own DYNAMIC, and its sh_link selects
    the symbol table whose strings elfdump reads. The runtime table has its own VA. -/
private def associationRows (see : Association → NameUse → α) : DirectoryReading (List ((Nat ⊕ Nat) × List α)) := fun size roots tables rows => do
  let f := roots.f
  let sec := fun (i : Nat) => single (roots.sections[i]?).toList
  let stride := fun (s : Entry) => field f (s.base+f.pick 36 56) f.width
  let stopped := fun (i : Nat) => rows[i]?.map fun (tag,val) => (tag, (pure val : Reading Nat),roots.named.file.pos+(2*i+1)*f.width)
  let nominal ← (roots.sections.toList.filter (·.kind == 0x6ffffffc)).mapM fun s => do
    let syms ← sec s.info
    let strs ← sec syms.info
    let sw := f.pick 16 24
    unless [2,11].contains syms.kind && strs.kind == 3 && (← stride s) == 4 && (← stride syms) == sw &&
        syms.file.len == s.file.len/4*sw do throw "invalid linked symbol information"
    let directory := fun i => do
      let d ← sec (← field f (s.base+f.rowInfo false+4) 4)
      unless d.kind == 6 && (← stride d) == 2*f.width && (i+1)*(2*f.width) ≤ d.file.len do throw "invalid syminfo directory row"
      if d.file.pos == roots.named.file.pos then
        if let some found := stopped i then return found
      let pos := d.file.pos+i*(2*f.width)
      return (← field f pos f.width,field f (pos+f.width) f.width,pos+f.width)
    return (.inl s.base,← infoTable see f size s.file directory (fetch strs.file) true)
  let vs := NeededRead.values rows
  if roots.runtime.isNone || [0x6ffffeff,0x6ffffdfe,0x6ffffdff].all (fun t => (vs t).isEmpty) then return nominal
  let va ← single (vs 0x6ffffeff)
  let sz ← single (vs 0x6ffffdfe)
  let ent ← single (vs 0x6ffffdff)
  unless ent == 4 do throw "unsupported runtime syminfo entry size"
  let strs := pure (tables.getLastD .empty)
  let indexed := fun (i : Nat) => single (stopped i).toList
  let run := (infoTable see f size ⟨va,sz⟩ indexed strs).run
  return nominal ++ (← roots.pages.mapM fun q => return (.inr q,← atLoad size roots.programs q run))

def associations : DirectoryReading (List (Nat × List Association)) := fun size g ts rs =>
  List.map (fun (key,as) => (key.elim id id,as)) <$> associationRows (fun a _ => a) size g ts rs

/-- Identify an incoming reading by its section or LOAD world and symbol ordinal.
    Its prospective file supplies the word and pool. Its original supplies the name. -/
def Original.nameFields (o : Original src m) :=
  let r := associationRows fun a u => do
    let (pos,t) ← u
    let .inr (_,name) := a.target | none
    return (pos,t,name)
  (((o.query r o.rows).run.run src).toOption.getD []).flatMap fun (owner,as) =>
    as.zipIdx.filterMap fun (slot,j) => slot.map ((owner,j),·)

abbrev NameFields := List (((Nat ⊕ Nat) × Nat) × (Nat × ByteArray × ByteArray))

def incoming (original final : NameFields) : Nat → List (ByteArray × ByteArray) :=
  let key := fun (r : (Nat ⊕ Nat) × Nat) => (r.1.isLeft,r.1.elim id id,r.2)
  let names := Std.HashMap.ofList (original.map fun (r,_,_,n) => (key r,n))
  let words := final.foldr (init := ({} : Std.HashMap Nat (List (ByteArray × ByteArray)))) fun (r,pos,t,_) m =>
    match names[key r]? with
    | some n => m.alter pos fun ds => some ((t,n) :: ds.getD [])
    | none => m
  fun pos => words[pos]?.getD []

/-- Ordered owners and auxiliary requirements. GNU ld.so follows the successor
    links. The bounded domain also requires those links to agree with the counts. -/
def versionRequirements : DirectoryReading (List (Nat × List VersionDemand)) := fun size roots tables rows => do
  let vs := NeededRead.values rows
  if roots.runtime.isNone || (vs 0x6ffffffe).isEmpty then return []
  let va ← single (vs 0x6ffffffe)
  let count ← single (vs 0x6fffffff)
  unless count ≤ size / 16 do throw "invalid runtime version count"
  let f := roots.f
  let pool := tables.getLastD .empty
  let demand : Reading (List VersionDemand) := do
    let words ← Editor.Versions.wordQuery f f.limit va (f.limit-va) count false
    words.mapM fun (owner,word,index) => do
      let name ← liftExcept (Editor.StringPool.lookup pool index)
      if owner then return .owner name
      return .version name (← field f (word-8) 4) ((← field f (word-4) 2) &&& 2 != 0)
        (← field f (word-2) 2)
  roots.pages.mapM fun page => return (page,← atLoad size roots.programs page demand.run)

abbrev Original.requirements (o : Original src anyFormat) := o.query versionRequirements
def readDirectory? (src : ByteArray) (r : DirectoryReading α) (anyFormat := false) := do
  let o ← original? src anyFormat
  (o.query r o.rows).run.run src |>.toOption
abbrev runtimeVersions? (src : ByteArray) (anyFormat := false) := readDirectory? src versionRequirements anyFormat
abbrev symbolAssociations? (src : ByteArray) (anyFormat := false) := readDirectory? src associations anyFormat

def Original.agrees [BEq α] (o : Original src anyFormat) (r : DirectoryReading α) (p : DynamicRows.Plan) :=
  p.bytes == o.root.named.file.bytes src || ((o.query r o.rows).run.run src).toOption.any fun old =>
    ((o.query r p.after).run.run (View.schedule src (o.write p.bytes))).toOption == some old
abbrev Original.versionsAllow (o : Original src anyFormat) := o.agrees versionRequirements

theorem Original.requirements_sameRoots (o : Original src anyFormat) (new : List Row)
    (addr : NeededRead.values new 0x6ffffffe = NeededRead.values o.rows 0x6ffffffe)
    (count : NeededRead.values new 0x6fffffff = NeededRead.values o.rows 0x6fffffff) :
    o.requirements new = o.requirements o.rows := by
  simp only [Original.requirements,Original.query,versionRequirements,addr,count]

/-- Equivalent GNU roots may follow different original bytes. Only the second
    query's reached fields must survive the write for it to transport. -/
theorem Original.agrees_of_original [BEq α] [LawfulBEq α] (o : Original src anyFormat) (r : DirectoryReading α) (p : DynamicRows.Plan)
    (old : (o.query r o.rows).run.run src = .ok ds)
    (new : (o.query r p.after).run.run src = .ok ds)
    (paid : preserves src ((o.query r p.after).run.spans src) (o.write p.bytes))
    (bounds : ∀ a ∈ (o.query r p.after).run.spans src, a.stop ≤ src.size) : o.agrees r p = true := by
  have kept := (o.query r p.after).run.locality src (emit src (o.write p.bytes)) fun a h =>
    OldStorage.emit_keeps _ _ _ _ paid h (bounds a h)
  simp [Original.agrees,View.schedule_eq,old,kept.trans new,Except.toOption]

theorem Original.versionsAllow_of_original (o : Original src anyFormat) (p : DynamicRows.Plan)
    (old : (o.requirements o.rows).run.run src = .ok ds)
    (new : (o.requirements p.after).run.run src = .ok ds)
    (paid : preserves src ((o.requirements p.after).run.spans src) (o.write p.bytes))
    (bounds : ∀ a ∈ (o.requirements p.after).run.spans src, a.stop ≤ src.size) : o.versionsAllow p = true :=
  o.agrees_of_original versionRequirements p old new paid bounds

theorem Original.versionsAllow_of_frame (o : Original src anyFormat) (p : DynamicRows.Plan)
    (sameRoots : o.requirements p.after = o.requirements o.rows)
    (read : (o.requirements o.rows).run.run src = .ok old)
    (paid : preserves src ((o.requirements o.rows).run.spans src) (o.write p.bytes))
    (bound : ∀ a ∈ (o.requirements o.rows).run.spans src, a.stop ≤ src.size) : o.versionsAllow p = true :=
  o.versionsAllow_of_original p read (sameRoots ▸ read) (sameRoots ▸ paid) (sameRoots ▸ bound)

def licensed (o : Original src anyFormat) (raw : ByteArray) (extra : List Area) : Bool :=
  let held := o.routing ++ extra
  raw.size == o.root.named.file.len && o.root.named.file.stop ≤ src.size &&
    held.all (·.stop ≤ src.size) && preserves src held (o.write raw)

structure FilePlan (src : ByteArray) (unmarked := true) (positioned := false) (anyFormat := false) where
  input : Original src anyFormat
  raw : ByteArray
  after : List Row
  encoded : DynamicRows.scan input.root.f raw = .ok after
  samePools : key after = key input.rows
  lines : List (List ByteArray)
  namesAfter : names input.tables after = some lines
  extra : List Area
  externalReads : input.support? after raw unmarked positioned = some extra
  frame : licensed input raw extra

def FilePlan.output (p : FilePlan src unmarked positioned anyFormat) := emit src (p.input.write p.raw)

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

theorem FilePlan.capture (p : FilePlan src unmarked positioned anyFormat) :
    p.output.size = src.size ∧ (∃ fresh : Original p.output anyFormat, fresh.root = p.input.root ∧
      fresh.rows = p.after ∧ fresh.tables = p.input.tables ∧ fresh.lines = p.lines) ∧
    ∀ a ∈ p.input.routing ++ p.extra, a.bytes p.output = a.bytes src :=
  p.input.captureRows p.raw p.after p.encoded p.samePools p.lines p.namesAfter p.extra p.frame

theorem FilePlan.realizes (p : FilePlan src unmarked positioned anyFormat) :
    p.output.size = src.size ∧ observe src anyFormat = some (p.input.rows,p.input.lines) ∧
    observe p.output anyFormat = some (p.after,p.lines) ∧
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

def Filter.originalMarked (rule : Filter) (ts : List ByteArray) (rows : List Row) : List (List (Nat × Option Nat × Option ByteArray)) :=
  let old := markedNames ts rows
  match rule with
  | .needed us => old.map fun g => List.filter (fun (tag,_,n) => tag != 1 || !n.any us.contains) g
  | .paths => old

def Original.survivors (o : Original src true) (rule : Filter) :=
  let xs := (o.root.addressed false o.rows).dropLast
  o.root.addressed true <| compact xs (xs.map fun r => if rule.vote o.tables r == some true then some r else none)

def Original.filterImage (o : Original src true) (rule : Filter) :=
  DynamicRows.image o.root.f (o.root.named.file.bytes src) o.rows (o.survivors rule)

def retainedOrder (full paths : Bool) (after before : List Row) : Prop :=
  let previous := otherRows paths before
  let next := otherRows false after
  let split (rs : List (Nat × Nat × Option Nat)) := rs.partition fun r => r.1 == 0x7ffffffd || r.1 == 0x7fffffff
  if full then next = previous else split next = split previous

instance : Decidable (retainedOrder full paths after before) := by
  unfold retainedOrder; split <;> infer_instance

structure FilterResult (src : ByteArray) (rule : Filter) extends FilePlan src true true true where
  full : Bool
  retained : retainedOrder full rule.isPath (input.root.addressed false after) (input.root.addressed false input.rows)
  flags : markedNames input.tables after = rule.originalMarked input.tables input.rows
  wanted : lines = rule.lines input.lines
  versionFit : input.versionsAllow ⟨after,raw⟩
  bindings : input.agrees associations ⟨after,raw⟩

/-- Compare one original reading with the one the chosen publication will return. -/
def Original.accepts [BEq α] (o : Original src m) (r : DirectoryReading α)
    (p : FilePlan file u pos n) : Bool :=
  ((o.query r o.rows).run.run src).toOption.any fun a =>
    ((p.input.query r p.after).run.run p.output).toOption == some a

def Original.supplies [BEq α] (o : Original src m) (r : DirectoryReading α)
    (p : FilePlan file u pos n) (ws : Writes) : Bool :=
  let q := (p.input.query r p.after).run
  ((o.query r o.rows).run.run src).toOption.any fun old =>
    (q.run src).toOption == some old && preserves src (q.spans src) ws && (q.spans src).all (·.stop ≤ src.size)

theorem Original.accepts_of_source [BEq α] [LawfulBEq α] (o : Original src m) (r : DirectoryReading α)
    (p : FilePlan file u pos n) (ws : Writes) (writes : emit src ws = p.output)
    (grant : o.supplies r p ws) : o.accepts r p := by
  let q := (p.input.query r p.after).run
  cases h : (o.query r o.rows).run.run src with
  | error e => simp [Original.supplies,h,Except.toOption] at grant
  | ok v =>
    simp only [Original.supplies,h,Except.toOption,Option.any_some,Bool.and_eq_true,
      List.all_eq_true,decide_eq_true_eq] at grant
    have stable := q.locality src (emit src ws) fun a m =>
      OldStorage.emit_keeps _ _ _ _ grant.1.2 m (grant.2 a m)
    rw [writes] at stable
    simpa [Original.accepts,h,Except.toOption,← stable, q] using grant.1.1

theorem Original.accepts_reads [BEq α] [LawfulBEq α] (o : Original src m) (r : DirectoryReading α)
    (p : FilePlan file u pos n) (valid : o.accepts r p) :
    readDirectory? p.output r n = readDirectory? src r m := by
  obtain ⟨size,⟨fresh,roots,rows,tables,_⟩,_⟩ := p.capture
  have q : fresh.query r fresh.rows = p.input.query r p.after := by
    simp only [Original.query,roots,rows,tables,size]
  cases old : (o.query r o.rows).run.run src with
  | error e => simp [accepts,old,Except.toOption] at valid
  | ok a => simpa [accepts,readDirectory?,o.selected,fresh.selected,old,q,Except.toOption] using valid

theorem FilePlan.reads_of_agrees [BEq α] [LawfulBEq α] (p : FilePlan src unmarked positioned anyFormat) (r : DirectoryReading α)
    (allowed : p.input.agrees r ⟨p.after,p.raw⟩)
    (changed : p.raw ≠ p.input.root.named.file.bytes src) : readDirectory? p.output r anyFormat = readDirectory? src r anyFormat := by
  apply p.input.accepts_reads r p
  simpa only [Original.agrees,beq_eq_false_iff_ne.mpr changed,Bool.false_or,View.schedule_eq,
    Original.accepts,FilePlan.output,Original.write] using allowed

theorem FilterResult.runtime_versions (p : FilterResult src rule)
    (changed : p.raw ≠ p.input.root.named.file.bytes src) : runtimeVersions? p.output true = runtimeVersions? src true :=
  p.toFilePlan.reads_of_agrees versionRequirements p.versionFit changed

abbrev Result (src : ByteArray) (unwanted : List ByteArray) := FilterResult src (.needed unwanted)

/-- Qualify a proposed stable-size table encoding from its original consumers. -/
def Original.place? (o : Original src anyFormat) (after : List Row) (raw : ByteArray)
    (encoded : DynamicRows.scan o.root.f raw = .ok after) (desired : List (List ByteArray))
    (keys : key after = key o.rows) (reads : names o.tables after = some desired) (unmarked := true) (positioned := false) :
    Option {p : FilePlan src unmarked positioned anyFormat // p.input = o ∧ p.after = after ∧ p.lines = desired ∧ p.raw = raw} := do
  let ⟨extra,allowed⟩ ← (o.support? after raw unmarked positioned).attach
  if checked : licensed o raw extra then
    return ⟨⟨o,raw,after,encoded,keys,desired,reads,extra,allowed,checked⟩,rfl,rfl,rfl,rfl⟩
  else none

@[simp] private theorem unchanged_root (r : Row) : redirect none r = r := by
  obtain ⟨t,x⟩ := r; simp [redirect]

/-- These are equations on the proposed rows and original string tables, before any file is written. -/
def Original.rowsOK (o : Original src true) (rule : Filter) (p : DynamicRows.Plan) (full := true) : Prop :=
  key p.after = key o.rows ∧ names o.tables p.after = some (rule.lines o.lines) ∧
    retainedOrder full rule.isPath (o.root.addressed false p.after) (o.root.addressed false o.rows) ∧
    markedNames o.tables p.after = rule.originalMarked o.tables o.rows

instance (o : Original src true) (rule : Filter) (p : DynamicRows.Plan) (full : Bool) : Decidable (o.rowsOK rule p full) := by
  unfold Original.rowsOK; infer_instance

abbrev Original.proposal (o : Original src true) (rs : List Row) (to : Option Nat) :=
  DynamicRows.image o.root.f (o.root.named.file.bytes src) o.rows (rs.map (redirect to))

/-- The original table's bounds and numeric words suffice to serialize the supplied live rows. -/
def Original.withWire (o : Original src anyFormat) (live : List Row)
    (use : (let p := DynamicRows.image o.root.f (o.root.named.file.bytes src) o.rows live
            DynamicRows.scan o.root.f p.bytes = .ok p.after) → Option α) : Option α :=
  if fit : (∀ r ∈ live, DynamicRows.Fits o.root.f r) ∧ live.length ≤ o.rows.dropLast.length then
    use (DynamicRows.image_of_values o.scan fit.1 fit.2).2
  else none

/-- One file constructor for both operands. Original consumers determine the
    resulting names, modifier associations and intact sequence of other occurrences. -/
def Original.assemble? (o : Original src true) (rule : Filter) (rs : List Row) (to : Option Nat) (full := true) :
    Option {r : FilterResult src rule // r.full = full} := do
  let live := rs.map (redirect to)
  let p := DynamicRows.image o.root.f (o.root.named.file.bytes src) o.rows live
  if !to.isNone then
    let old ← (o.requirements o.rows).run.run src |>.toOption
    guard (((o.requirements p.after).run.run src).toOption == some old)
  o.withWire live fun wire => do
    if check : o.versionsAllow p && o.agrees associations p then
      if reads : o.rowsOK rule p full then
        have joint : o.versionsAllow p ∧ o.agrees associations p := by simpa only [Bool.and_eq_true] using check
        let ⟨file,input,after,lines,raw⟩ ← o.place? p.after p.bytes wire _ reads.1 reads.2.1 true true
        return ⟨⟨file,full,by simpa only [input,after] using reads.2.2.1,
          by simpa only [input,after] using reads.2.2.2,by simpa only [input] using lines,
          by simpa only [input,after,raw] using joint.1,
          by simpa only [input,after,raw] using joint.2⟩,rfl⟩
      else none
    else none

/-- Insert each original role at its remaining physical slot or metadata rank and solve the spelling at the elected row. -/
private def fillSites (operand : Nat → Nat → Option Nat) (other : List Row) (next used column : Nat) :
    List (Nat × Option Nat × Option Row) → Option (List Row)
  | [] => some other
  | (target,flag,role)::rest => do
    let mods := flag.toList.map (0x6ffffdfd,·)
    let gap := min (if role.isSome then target-used else target-next-mods.length) other.length
    let pos := next+mods.length+gap
    let row ← match role with | some r => some r | none => (operand pos column).map (1,·)
    return other.take gap ++ mods ++ row :: (← fillSites operand (other.drop gap) (pos+1) (used+gap) (column+role.isNone.toNat) rest)

def Original.residents (o : Original src true) (rule : Filter) (full := true) : List (List Row) := Id.run do
  let goals := o.tables.zip (rule.lines o.lines)
  let count := (goals.head?.map (·.2.length)).getD 0
  if count == 0 || !goals.all (fun g => g.2.length == count) then return []
  let some (owners,_) := deletionSupport? src o.root o.rows [o.root.named.file] | return []
  let xs := (o.root.addressed false o.rows).dropLast
  let sites := (xs.zipIdx.filter (·.1.1 == 1)).map fun (_,j) =>
    (j,((xs[j-1]?).filter (·.1 == 0x6ffffdfd)).map Prod.snd)
  let aux (t : Nat) := !full && (t == 0x7ffffffd || t == 0x7fffffff)
  let base := ((xs.zip o.rows.tail).filter fun (r,s) =>
    r.1 != 1 && !(rule.isPath && [15,29].contains r.1) && !(r.1 == 0x6ffffdfd && (s.1 == 1 || aux s.1))).map Prod.fst
  let other := base.filter (fun r => !aux r.1)
  let auxSites := (base.zipIdx.filter (fun (r,_) => aux r.1)).mapIdx (fun n (r,i) => (i-n,r))
  let edges := (rule.originalMarked o.tables o.rows).headD []
  let fields := o.nameFields
  let extra := incoming fields fields
  let operand (pos k : Nat) :=
    let word := o.root.named.file.pos+(2*pos+1)*o.root.f.width
    Addition.resident? src (o.routing ++ owners) o.root.f word o.tables (fun t => ((goals.lookup t).getD [])[k]?.getD .empty) (extra word)
  let offers (fixed : Bool) := (List.range (sites.length+1-count)).filterMap fun start => do
    let shift := (sites.take start).foldl (fun n s => n+1+s.2.toList.length) 0
    guard (!fixed || shift != 0)
    let ws := (sites.drop start).take count
    let ws := if fixed then ws else ws.map fun (pos,flag) => (pos-shift,flag)
    let wants := if full then ws.map (fun (pos,flag) => (pos,flag,none)) else
      edges.mapIdx fun i (tag,flag,_) =>
        let j := (edges.take i).countP (·.1 == 1)
        if tag == 1 then ((ws.getD j (0,none)).1,flag,none)
        else let (rank,r) := auxSites.getD (i-j) (0,(0,0)); (rank,flag,some r)
    o.root.addressed true <$> fillSites operand other 0 0 0 wants
  return offers false ++ offers true

def Original.candidate? (o : Original src true) (rule : Filter) (full : Bool) :
    Option {p : FilterResult src rule // p.full = full} := do
  let choose (rs : List Row) := o.assemble? rule rs none full <|> o.root.sections.toList.findSome? fun s =>
    if s.kind == 0x6ffffffe then o.assemble? rule rs (some s.va) full else none
  choose (o.survivors rule) <|> (o.residents rule full).findSome? choose

def filterPlan? (src : ByteArray) (rule : Filter) : Option (FilterResult src rule) := do
  let o ← original? src true
  (o.candidate? rule true).map Subtype.val <|> (o.candidate? rule false).map Subtype.val

/-- Original resources for one represented order and optional GNU version root.
    Named rows, modifier associations and version demands use the original pools.
    Neither the dispatcher nor the resulting file is an input. -/
structure Grant (o : Original src true) (rule : Filter) (rs : List Row) (to : Option Nat)
    (ds : List (Nat × List VersionDemand)) (full := true) : Prop where
  order : rs = o.survivors rule ∨ rs ∈ o.residents rule full
  root : to = none ∨ ∃ s ∈ o.root.sections.toList, s.kind == 0x6ffffffe ∧ to = some s.va
  fits : ∀ r ∈ rs.map (redirect to), DynamicRows.Fits o.root.f r
  room : rs.length ≤ o.rows.dropLast.length
  rows : o.rowsOK rule (o.proposal rs to) full
  prior : (o.requirements o.rows).run.run src = .ok ds
  supplied : (o.requirements (o.proposal rs to).after).run.run src = .ok ds
  frame : preserves src ((o.requirements (o.proposal rs to).after).run.spans src) (o.write (o.proposal rs to).bytes)
  bounds : ∀ a ∈ (o.requirements (o.proposal rs to).after).run.spans src, a.stop ≤ src.size
  ordinals : ∃ old, (o.query associations o.rows).run.run src = .ok old ∧
    (o.query associations (o.proposal rs to).after).run.run src = .ok old ∧
    preserves src ((o.query associations (o.proposal rs to).after).run.spans src) (o.write (o.proposal rs to).bytes) ∧
    ∀ a ∈ (o.query associations (o.proposal rs to).after).run.spans src, a.stop ≤ src.size
  permissions : ∃ extra, o.support? (o.proposal rs to).after (o.proposal rs to).bytes true true = some extra ∧
    licensed o (o.proposal rs to).bytes extra

theorem Grant.candidate {o : Original src true} (g : Grant o rule rs to ds full) :
    ∃ p, o.candidate? rule full = some p := by
  obtain ⟨extra,support,bytes⟩ := g.permissions
  obtain ⟨_,prior,supply,paid,room⟩ := g.ordinals
  have symbols := o.agrees_of_original associations (o.proposal rs to) prior supply paid room
  have allowed := o.versionsAllow_of_original (o.proposal rs to) g.prior g.supplied g.frame g.bounds
  have available : (o.assemble? rule rs to full).isSome := by
    obtain ⟨_,_,fit,len,roles,prior,supplied,_⟩ := g
    cases to <;> simp [Original.assemble?,Original.withWire,guard,prior,supplied,Except.toOption,roles,allowed,symbols,Original.place?,support,bytes,Option.attach] <;> simpa using And.intro fit len
  let sectionAt rs (s : Entry) := if s.kind == 0x6ffffffe then o.assemble? rule rs (some s.va) full else none
  let choose rs := o.assemble? rule rs none full <|> o.root.sections.toList.findSome? (sectionAt rs)
  have root : (choose rs).isSome := by
    simp only [choose,Option.orElse_eq_orElse,Option.orElse_eq_or,Option.isSome_or,Bool.or_eq_true,List.findSome?_isSome_iff]
    rcases g.root with rfl|⟨s,hs,kind,rfl⟩
    · exact Or.inl available
    · exact Or.inr ⟨s,hs,by simpa [sectionAt,beq_iff_eq.mp kind] using available⟩
  apply Option.isSome_iff_exists.mp
  unfold Original.candidate?
  change (choose (o.survivors rule) <|> (o.residents rule full).findSome? choose).isSome
  simp only [Option.orElse_eq_orElse,Option.orElse_eq_or,Option.isSome_or,Bool.or_eq_true,List.findSome?_isSome_iff]
  rcases g.order with rfl|m
  · exact Or.inl root
  · exact Or.inr ⟨rs,m,root⟩

theorem Grant.plan {o : Original src true} (g : Grant o rule rs to ds full) :
    ∃ p, filterPlan? src rule = some p ∧ (full = true → p.full = true) := by
  obtain ⟨p,h⟩ := g.candidate
  cases full with
  | true => exact ⟨p.val,by simp [filterPlan?,o.selected,h],fun _ => p.property⟩
  | false =>
    cases qualified : o.candidate? rule true with
    | none => exact ⟨p.val,by simp [filterPlan?,o.selected,h,qualified],by simp⟩
    | some q => exact ⟨q.val,by simp [filterPlan?,o.selected,qualified],by simp⟩

def FilterSource (src : ByteArray) (rule : Filter) := ∃ o, original? src true = some o ∧
  (∀ r ∈ o.survivors rule, DynamicRows.Fits o.root.f r) ∧ (o.survivors rule).length ≤ o.rows.dropLast.length ∧
  o.rowsOK rule (o.filterImage rule) ∧ o.versionsAllow (o.filterImage rule) ∧ o.agrees associations (o.filterImage rule) ∧ ∃ extra,
    o.support? (o.filterImage rule).after (o.filterImage rule).bytes true true = some extra ∧ licensed o (o.filterImage rule).bytes extra

def filter? (src : ByteArray) (rule : Filter) :=
  (filterPlan? src rule).map fun p => if p.after == p.input.rows then src else p.output

theorem FilterSource.plan (h : FilterSource src rule) :
    ∃ p, filterPlan? src rule = some p ∧ p.raw = (p.input.filterImage rule).bytes ∧
      p.after.dropLast = p.input.survivors rule := by
  obtain ⟨o,input,fit,len,reads,versions,symbols,extra,support,bytes⟩ := h
  have one : ∃ p, o.assemble? rule (o.survivors rule) none = some p ∧ p.val.raw = (p.val.input.filterImage rule).bytes ∧
      p.val.after.dropLast = p.val.input.survivors rule := by
    have ident : redirect none = id := funext unchanged_root
    unfold Original.filterImage at versions symbols support bytes reads
    have valid : (∀ r ∈ o.survivors rule, DynamicRows.Fits o.root.f r) ∧
        (o.survivors rule).length ≤ o.rows.dropLast.length := ⟨fit,len⟩
    simp [Original.assemble?,Original.withWire,ident,reads,versions,symbols,Original.place?,support,bytes,Option.attach,Original.filterImage]
    simp only [DynamicRows.image]
    refine ⟨_,⟨by simpa using valid,rfl⟩,rfl,?_⟩
    simp
  obtain ⟨p,done,raw,after⟩ := one
  exact ⟨p.val,by simp [filterPlan?,Original.candidate?,input,done],raw,after⟩

def FilterResult.Readings (p : FilterResult src rule) (f : Original out true) : Prop :=
  original? out true = some f ∧ f.root = p.input.root ∧ f.rows = p.after ∧ f.tables = p.input.tables ∧
    f.lines = rule.lines p.input.lines ∧ retainedOrder p.full rule.isPath (p.input.root.addressed false f.rows) (p.input.root.addressed false p.input.rows) ∧
    markedNames f.tables f.rows = rule.originalMarked p.input.tables p.input.rows

/-- Observations of the actual winning file, including the identity branch. -/
structure FilterResult.Published (p : FilterResult src rule) (out : ByteArray) : Prop where
  size : out.size = src.size
  fresh : ∃ f : Original out true, p.Readings f
  unchanged : p.after = p.input.rows → out = src
  versions : runtimeVersions? out true = runtimeVersions? src true
  bindings : symbolAssociations? out true = symbolAssociations? src true
  frame : ∀ a ∈ p.input.routing ++ p.extra, a.bytes out = a.bytes src

theorem FilterResult.Published.runtime_rows {p : FilterResult src rule} (h : p.Published out) :
    runtimeRows src true = .ok (p.input.root.runtime.map fun _ => p.input.rows) ∧
    runtimeRows out true = .ok (p.input.root.runtime.map fun _ => p.after) := by
  obtain ⟨f,_,root,rows,_⟩ := h.fresh
  exact ⟨p.input.runtime_rows,by simpa [root,rows] using f.runtime_rows⟩

theorem FilterResult.publishes (p : FilterResult src rule) (win : filterPlan? src rule = some p) :
    ∃ out, filter? src rule = some out ∧ p.Published out := by
  have reads {out} (f : Original out true) (root : f.root = p.input.root) (rows : f.rows = p.after)
      (tables : f.tables = p.input.tables) (names : f.lines = rule.lines p.input.lines) : p.Readings f :=
    ⟨f.selected,root,rows,tables,names,by simpa only [rows] using p.retained,by simpa only [tables,rows] using p.flags⟩
  by_cases same : p.after = p.input.rows
  · have names := Option.some.inj (p.input.nameRead.symm.trans (same ▸ p.namesAfter))
    exact ⟨src,by simp [filter?,win,same],rfl,⟨p.input,reads _ rfl same.symm rfl (names.trans p.wanted)⟩,
      fun _ => rfl,rfl,rfl,fun _ _ => rfl⟩
  · obtain ⟨size,⟨f,root,rows,tables,names⟩,frame⟩ := p.toFilePlan.capture
    have changed : p.raw ≠ p.input.root.named.file.bytes src := by
      intro eq; exact same (Except.ok.inj ((eq ▸ p.encoded).symm.trans p.input.scan))
    exact ⟨p.output,by simp [filter?,win,same],size,⟨f,reads _ root rows tables (names.trans p.wanted)⟩,
      fun h => (same h).elim,p.runtime_versions changed,p.toFilePlan.reads_of_agrees associations p.bindings changed,frame⟩

theorem FilterSource.realizes (h : FilterSource src rule) : ∃ (p : FilterResult src rule) (out : ByteArray),
    filter? src rule = some out ∧ out.size = src.size ∧
    observe src true = some (p.input.rows,p.input.lines) ∧ observe out true = some (p.after,rule.lines p.input.lines) ∧
    p.after.dropLast = p.input.survivors rule ∧
    (p.after = p.input.rows → out = src) ∧ ∀ a ∈ p.input.routing ++ p.extra, a.bytes out = a.bytes src := by
  obtain ⟨p,selected,_,order⟩ := h.plan
  obtain ⟨out,win,done⟩ := p.publishes selected
  obtain ⟨f,_,_,rows,_,names,_⟩ := done.fresh
  exact ⟨p,out,win,done.size,p.input.observed,by simpa only [rows,names] using f.observed,order,done.unchanged,done.frame⟩

abbrev Original.image (o : Original src true) (unwanted : List ByteArray) := o.filterImage (.needed unwanted)
abbrev Source (src : ByteArray) (unwanted : List ByteArray) := FilterSource src (.needed unwanted)
abbrev qualify? (src : ByteArray) (unwanted : List ByteArray) := filterPlan? src (.needed unwanted)
abbrev edit? (src : ByteArray) (unwanted : List ByteArray) := filter? src (.needed unwanted)
abbrev realizes (h : Source src unwanted) := FilterSource.realizes h

end ElfTheory.Removal
