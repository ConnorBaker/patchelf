import ElfTheory.FirstPath
import Editor.SearchPath
import Std.Data.Iterators.Lemmas.Producers.Range

namespace ElfTheory.FirstPath
open Editor Editor.Header Acquisition

private abbrev stage (p : Plan src name role) := emit src (p.metadata ++ [(p.installAt,p.appended)])
private abbrev extent (p : Plan src name role) := max src.size (p.installAt+p.appended.size)
private abbrev table (p : Plan src name role) := p.original.root.named.file
private abbrev poolAt (p : Plan src name role) : Area := ⟨p.pos,p.payload.size⟩
private abbrev lastWrites (p : Plan src name role) : Writes := [(table p |>.pos,p.raw)]
private abbrev directory (p : Plan src name role) := (Removal.roots (extent p) true).run
private abbrev mapping (p : Plan src name role) (g : Removal.Roots) :=
  (NeededRead.mapped g.programs p.va p.payload.size g.pages).run
private abbrev notes (p : Plan src name role) := ResolutionNote.noteState (extent p)
private abbrev sectionDir (p : Plan src name role) := (ResolutionNote.sectionDirectory (extent p)).run
private def labelRoots (r : ByteArray × Array Entry × Area) := (r.2.2,r.2.1.toList.map (·.nameIndex))
private def frame (p : Plan src name role) (g : Removal.Roots) := (directory p).spans (stage p) ++
  (mapping p g).spans (stage p) ++ (notes p).spans (stage p) ++ (sectionDir p).spans (stage p)

/-- Check the original resources and changed directories before installing the
    DYNAMIC row. The bounds license the exact reader spans. -/
def Plan.capacity (p : Plan src name role) (g : Removal.Roots) :=
  let o := p.original
  let a := table p
  let f := o.root.f
  let old := p.pool.file.bytes src
  0 ∉ name.data ∧ a.stop ≤ src.size ∧ p.pool.file.stop ≤ src.size ∧ p.tail.file.stop ≤ src.size ∧
    (p.tail.file.pos < p.pos+p.payload.size ∨ preserves src [p.tail.file] p.writes) ∧
    (p.labels = p.pool ∨ p.tail = p.labels ∨ (p.labels.file.stop ≤ src.size ∧ preserves src [p.labels.file] p.writes)) ∧
    (decoded (o.root.sections.toList.map (·.nameIndex)) (p.labels.file.bytes src)).toOption = some p.names ∧
    (a.stop ≤ p.installAt ∨ p.installAt+p.appended.size ≤ a.pos) ∧ p.metadata.all (fun w => w.1+w.2.size ≤ src.size) ∧
    o.rows.length < (a.bytes src).size/(2*f.width) ∧
    (Dynamic.Named.cellAt f (a.bytes src) o.rows.length).toOption = some (0,p.term) ∧
    p.va < 256^f.width ∧ p.payload.size < 256^f.width ∧ p.pool.file.len < 256^f.width ∧
    o.tables = [old,old,old] ∧ NeededRead.values o.rows role.tag = [] ∧
    NeededRead.values o.rows 5 = [p.pool.va] ∧ NeededRead.values o.rows 10 = [p.pool.file.len] ∧
    g.programs = p.programs ∧ g.sections = p.sections ∧
    g.f.wide = f.wide ∧ g.f.big = f.big ∧ g.named.file = a ∧
    g.runtime.va = o.root.runtime.va ∧ g.strings = poolAt p ∧ g.linked = poolAt p ∧
    ((mapping p g).run (stage p)).toOption = some (poolAt p) ∧
    ((sectionDir p).run (stage p)).toOption.map labelRoots = some (p.labelArea,o.root.sections.toList.map (·.nameIndex)) ∧
    (notes p).run (stage p) = ResolutionNote.state src ∧
    (frame p g).all (·.stop ≤ (stage p).size) ∧ preserves (stage p) (frame p g) (lastWrites p)

instance (p : Plan src name role) (g : Removal.Roots) : Decidable (p.capacity g) := by
  unfold Plan.capacity
  dsimp only
  repeat' refine @instDecidableAnd _ _ ?_ ?_
  all_goals infer_instance

private theorem ok_of_some {r : Except String α} (h : r.toOption = some x) : r = .ok x := by
  cases r <;> simp_all [Except.toOption]

private theorem format_eq {a b : Format} (x : a.wide = b.wide) (y : a.big = b.big) : a = b := by
  cases a; cases b; simp_all

private theorem appended_parts (p : Plan src name role)
    (full : (p.tail.file.bytes src).size = p.tail.file.len)
    (kept : p.pos+p.payload.size ≤ p.tail.file.pos → p.tail.file.bytes out = p.tail.file.bytes src)
    (installed : (Area.mk p.installAt p.appended.size).bytes out = p.appended) :
    (poolAt p).bytes out = p.payload ∧ p.tailArea.bytes out = p.tail.file.bytes src := by
  let pad := (ByteArray.mk (Array.replicate (p.pos-src.size) (0 : UInt8)))
  let old := p.tailData
  have start : p.installAt+pad.size = p.pos := by
    have : pad.size = p.pos-src.size := Array.size_replicate
    unfold Plan.installAt; omega
  have len : p.appended.size = pad.size+p.payload.size+old.size := by
    simp only [Plan.appended,ByteArray.size_append,pad,old]
  have part (i : Nat) (b : ByteArray) (fits : i+b.size ≤ p.appended.size)
      (read : p.appended.extract i (i+b.size) = b) : (Area.mk (p.installAt+i) b.size).bytes out = b := by
    have h := congrArg (fun a : ByteArray => a.extract i (i+b.size)) installed
    simp only [Area.bytes,Area.stop,ByteArray.extract_extract,Nat.min_eq_left (show p.installAt+i+b.size ≤ p.installAt+p.appended.size by omega),
      ← Nat.add_assoc,read] at h
    exact h
  constructor
  · have eq : p.appended.extract pad.size (pad.size+p.payload.size) = p.payload :=
      ByteArray.extract_middle pad p.payload old
    simpa [poolAt,start] using part pad.size p.payload (by omega) eq
  · by_cases fits : p.pos+p.payload.size ≤ p.tail.file.pos
    · simpa [Plan.tailArea,Nat.max_eq_right fits] using kept fits
    have before : p.tail.file.pos ≤ p.pos+p.payload.size := Nat.le_of_lt (Nat.lt_of_not_ge fits)
    have source : old = p.tail.file.bytes src := by simp [old,Plan.tailData,fits]
    have eq : p.appended.extract (pad.size+p.payload.size) (pad.size+p.payload.size+old.size) = old :=
      ByteArray.extract_append_eq_right ByteArray.size_append.symm (by rw [ByteArray.size_append])
    simpa only [← Nat.add_assoc,start,Plan.tailArea,Nat.max_eq_left before,source,← full] using part _ old (by omega) eq

private theorem decoded_retained {indices : List Nat} {pool : ByteArray}
    (old : decoded indices pool = .ok xs) (tail : ByteArray) : decoded indices (pool ++ tail) = .ok xs := by
  induction indices generalizing xs with
  | nil => exact old
  | cons i is ih =>
    simp only [decoded,List.mapM_cons] at old ⊢
    cases h : StringPool.lookup pool i with
    | error e => rw [h] at old; contradiction
    | ok b =>
      rw [h] at old
      rw [StringPool.retained _ tail h]
      cases rest : is.mapM (StringPool.lookup pool) with
      | error e => rw [rest] at old; contradiction
      | ok bs =>
        rw [rest] at old
        rw [show is.mapM (StringPool.lookup (pool ++ tail)) = .ok bs from ih rest]
        exact old

private theorem labelDirectory_read {file : ByteArray} {size : Nat}
    (roots : ((ResolutionNote.sectionDirectory size).run.run file).toOption.map labelRoots = some (a,indices)) :
    (labelDirectory size).run.run file = decoded indices (a.bytes file) := by
  unfold labelDirectory
  rw [FirstPathSource.reading_bind]
  obtain ⟨⟨_,ss,r⟩,hr,eq⟩ := Option.map_eq_some_iff.mp roots
  rw [ok_of_some hr]
  cases eq
  change ((fetch r >>= fun b => (liftExcept (decoded (ss.toList.map (·.nameIndex)) b) : Reading _)).run.run file) = _
  rw [FirstPathSource.reading_bind]
  change ((liftExcept (decoded (ss.toList.map (·.nameIndex)) (r.bytes file)) : Reading _).run.run file) = _
  cases decoded (ss.toList.map (·.nameIndex)) (r.bytes file) <;> rfl

/-- Read the physical scalar serialization, appended spelling, section-linked
    pools and mapped pool from the actual output. The directory and NOTE reads
    are acquired after installing the transported sections and before replacing DYNAMIC. -/
theorem Plan.from_original (p : Plan src name role) (g : Removal.Roots)
    (dir : (directory p).run (stage p) = .ok g) (available : p.capacity g) : p.Published := by
  obtain ⟨clean,dynRoom,poolRoom,tailRoom,holdTail,holdLabels,oldNames,forward,metabound,spare,next,vaBound,sizeBound,indexBound,
    oldTables,absent,oneVa,oneLen,programs,tailRoot,wide,big,tableSame,runtime,strings,linked,
    mapped,labelRootsRead,state,inFile,retained⟩ := available
  obtain ⟨xs,term,shape,_⟩ := Dynamic.scanned p.original.scan
  have eqFmt := format_eq wide big
  have srcSize (r : Area) (h : r.stop ≤ src.size) : (r.bytes src).size = r.len := by
    unfold Area.stop at h; simp [Area.bytes,Area.stop,ByteArray.size_extract,Nat.min_eq_left h]
  have ⟨width,scan⟩ := FirstPathSource.row_bytes p.original.scan spare (ok_of_some next) ⟨vaBound,sizeBound,indexBound⟩ role
  change p.raw.size = ((table p).bytes src).size at width
  change DynamicRows.scan p.original.root.f p.raw = .ok p.after at scan
  rw [srcSize _ dynRoom] at width
  obtain ⟨tableBytes,suffix,outSize⟩ := FirstPathSource.installed src p.raw p.appended (table p).pos p.installAt p.metadata
    (by simpa only [width,Area.stop] using dynRoom) (Nat.min_le_left ..) (by simpa [width,Area.stop] using forward)
    (by simpa [List.all_eq_true] using metabound)
  change (Area.mk (table p).pos p.raw.size).bytes p.output = p.raw at tableBytes
  rw [width] at tableBytes
  have rows : DynamicRows.scan g.f (g.named.file.bytes p.output) = .ok p.after := by
    rw [eqFmt,tableSame,show (table p).bytes p.output = p.raw from tableBytes,scan]
  have output : p.output = emit (stage p) (lastWrites p) := by
    simp only [Plan.output,Plan.writes,emit,List.foldl_append,List.foldl_cons,List.foldl_nil,stage,lastWrites]
  have keeps (a : Area) (h : a ∈ frame p g) : a.bytes p.output = a.bytes (stage p) := by
    rw [output]; exact OldStorage.emit_keeps _ _ _ _ retained h (of_decide_eq_true (List.all_eq_true.mp inFile a h))
  have ⟨pay,tailBytes⟩ := appended_parts p (srcSize _ tailRoom) (fun h =>
    OldStorage.emit_keeps _ _ _ _ (holdTail.resolve_left (Nat.not_lt_of_ge h)) (by simp) tailRoom) suffix
  change p.tailArea.bytes p.output = p.tail.file.bytes src at tailBytes
  have labelRead : ((labelDirectory p.output.size).run.run p.output).toOption = some p.names := by
    rw [show p.output.size = extent p from outSize]
    have dirRoots := ((sectionDir p).locality (stage p) p.output fun a h => keeps a (by simp [frame,h]))
    have roots : ((sectionDir p).run p.output).toOption.map labelRoots = _ := dirRoots ▸ labelRootsRead
    rw [labelDirectory_read roots]
    by_cases shared : p.labels = p.pool
    · rw [Plan.labelArea,ite_eq_left shared]
      change (decoded _ ((poolAt p).bytes p.output)).toOption = _
      change (poolAt p).bytes p.output = p.payload at pay
      rw [pay]
      rw [shared] at oldNames
      exact congrArg Except.toOption (decoded_retained (ok_of_some oldNames) (name.push 0))
    · rw [Plan.labelArea,ite_eq_right shared]
      by_cases moved : p.tail = p.labels
      · rw [ite_eq_left moved,tailBytes,moved]
        exact oldNames
      · obtain ⟨room,licensed⟩ := (holdLabels.resolve_left shared).resolve_left moved
        rw [ite_eq_right moved,show p.labels.file.bytes p.output = p.labels.file.bytes src from
          OldStorage.emit_keeps _ _ _ _ licensed (by simp) room]
        exact oldNames
  have routes := FirstPathSource.pools (role:=role) (g:=g) p.original.rows shape p.pool.file.len p.term oneVa oneLen
    strings linked (a:=poolAt p)
    (((mapping p g).locality (stage p) p.output (fun a h => keeps a (by simp [frame,h]))).trans (ok_of_some mapped)) rfl pay
  have oldWidth := srcSize _ poolRoom
  have ⟨lines,newPath⟩ := FirstPathSource.names (role:=role) p.original.scan (oldTables ▸ p.original.nameRead) absent clean p.va p.payload.size p.term
  rw [oldWidth] at lines newPath
  have root : (Removal.roots p.output.size true).run.run p.output = .ok g := by
    rw [show p.output.size = extent p from outSize]
    exact ((directory p).locality (stage p) p.output (fun a h => keeps a (by simp [frame,h]))).trans dir
  have note : ResolutionNote.state p.output = ResolutionNote.state src := by
    change (ResolutionNote.noteState p.output.size).run p.output = _
    rw [show p.output.size = extent p from outSize]
    exact ((notes p).locality (stage p) p.output (fun a h => keeps a (by simp [frame,h]))).trans state
  exact ⟨⟨g,p.after,[p.payload,p.payload,p.payload],p.original.lines,root,rows,routes,lines⟩,
    programs,labelRead,tailRoot,tailBytes,congrArg Area.pos tableSame,congrArg Area.len tableSame,runtime,rfl,rfl,rfl,newPath,note⟩

/-- Executable original-source qualification. Reading the final file is a consequence. -/
def Plan.certificate? (p : Plan src name role) : Option {_u : Unit // p.Published} := do
  let ⟨g,dir⟩ ← ((directory p).run (stage p)).toOption.attach
  if available : p.capacity g then return ⟨(),p.from_original g (ok_of_some dir) available⟩ else none

/-- A bounded aligned successor is the selected EOF offer when its original size bytes
    and LOAD geometry agree and every earlier successor fails one of those readings. -/
theorem position_from_resources (o : Removal.Original src true) (pool p : Entry) (extra : List Area)
    {size idx floor j : Nat}
    (base : ExtendedLoad.start? src o.root.programs idx (max pool.alignment 1) size = some floor)
    (row : o.root.programs[idx]? = some p)
    (miss : matchesExtent p (extentMask o p extra) size floor = false)
    (room : j < (src.size+2*o.root.pages.foldl max 0-floor)/(max pool.alignment 1))
    (hit : let pos := floor+(j+1)*max pool.alignment 1
           matchesExtent p (extentMask o p extra) size pos ∧ (ExtendedLoad.offer? src o.root.programs idx pos size).isSome)
    (prior : ∀ i < j, let pos := floor+(i+1)*max pool.alignment 1
                      !(matchesExtent p (extentMask o p extra) size pos &&
                        (ExtendedLoad.offer? src o.root.programs idx pos size).isSome)) :
    position? o pool size idx extra false = some (floor+(j+1)*max pool.alignment 1) := by
  simp only [position?, Bool.false_eq_true, ↓reduceIte, base, row, miss, bind, Option.bind]
  rw [← Std.Iter.find?_toList, Std.Rco.toList_iter, ← List.range_eq_toList_rco]
  rw [List.find?_range_eq_some.mpr ⟨Bool.and_eq_true_iff.mpr hit,List.mem_range.mpr room,prior⟩]
  rfl

/-- A source-certified LOAD guarantees the ordinary setter publishes. An earlier
    admissible LOAD may supply another representation of the same readings. -/
theorem named_from_original {o : Removal.Original src true} {pool : Entry}
    {loc : ExtendedLoad.Offer src o.root.programs idx pos (pool.file.len+name.size+1)} {p : Plan src name role}
    (original : original? src name role = some (o,pool)) (inside : idx < o.root.programs.size)
    (start : position? o pool (pool.file.len+name.size+1) idx [] inFile = some pos)
    (geometry : ExtendedLoad.offer? src o.root.programs idx pos (pool.file.len+name.size+1) = some loc)
    (bound : bind? src name o pool loc [] role = some p)
    (paid : p.permitted) (source : p.certificate?.isSome)
    (priorMiss : earlier src name role = none) :
    ∃ q : Plan src name role, named? src name role = some q.output ∧ q.permitted ∧ q.Published := by
  obtain ⟨s,_⟩ := Option.isSome_iff_exists.mp source
  exact named_from original inside (candidate_from start geometry bound paid s.property) priorMiss

theorem set_from_original {o : Removal.Original src true} {pool : Entry}
    {loc : ExtendedLoad.Offer src o.root.programs idx pos (pool.file.len+name.size+1)} {p : Plan src name}
    (original : original? src name = some (o,pool)) (inside : idx < o.root.programs.size)
    (start : position? o pool (pool.file.len+name.size+1) idx [] inFile = some pos)
    (geometry : ExtendedLoad.offer? src o.root.programs idx pos (pool.file.len+name.size+1) = some loc)
    (bound : bind? src name o pool loc [] = some p)
    (paid : p.permitted) (source : p.certificate?.isSome)
    (priorMiss : Addition.setPath? src name false = none) :
    ∃ q : Plan src name, set? src name false = some q.output ∧ q.permitted ∧ q.Published := by
  obtain ⟨p,chosen,licensed⟩ := named_from_original original inside start geometry bound paid source priorMiss
  exact ⟨p,by simp [set?,chosen],licensed⟩

/-- The selected extension preserves each originally backed virtual subread,
    including the flags. A placement never needs to project that page again. -/
theorem Plan.page_read (p : Plan src name role) {q lo hi flags pos : Nat}
    (read : filePage? p.original.root.programs q lo hi = some (flags,pos)) :
    filePage? p.programs q lo hi = some (flags,pos) := by
  cases owner : pageOwner p.original.root.programs q lo with
  | none => simp [filePage?,owner] at read
  | some r =>
    obtain ⟨s,picked,perm,origin⟩ := p.loc.retains_owner owner
    simpa [filePage?,picked,perm,origin,Plan.programs] using
      (show (do return (r.info,← fileOrigin r q lo hi)) = some (flags,pos) by
        simpa [filePage?,owner] using read)

/-- The ordinary reader of the published file sees the same backing, permissions
    and bytes for every original piece covered by an enrolled receipt. -/
theorem Plan.published_read (p : Plan src name role) (paid : p.permitted) (pub : p.Published)
    (enroll : LoadMapping.originalFiles? src p.original.root.programs pages areas mask = some fs)
    (mem : (q,lo,hi) ∈ LoadMapping.pieces pages areas) (held : fs ⊆ p.held) :
    ∃ f : Removal.Original p.output true, Removal.original? p.output true = some f ∧
      ∃ flags pos, flags &&& mask = mask ∧ filePage? p.original.root.programs q lo hi = some (flags,pos) ∧
        filePage? f.root.programs q lo hi = some (flags,pos) ∧
        (Area.mk pos (hi-lo)).bytes p.output = (Area.mk pos (hi-lo)).bytes src := by
  obtain ⟨f,h⟩ := pub
  obtain ⟨flags,pos,perm,srcRead,_,bytes⟩ := LoadMapping.original_read enroll mem (fun _ m => p.retains paid (held m))
  exact ⟨f,f.selected,flags,pos,perm,srcRead,h.1 ▸ p.page_read srcRead,bytes⟩

/-- A fitting or representable path change retains every original file interval
    enrolled by the relocation reader, including a locally bound symbol referent. -/
theorem set_from_relocation (o : Removal.Original src)
    (gate : Addition.changesPath? src name force = some true)
    (capacity : Addition.Source src [name] (Addition.pathSelection force))
    (held : RelocationTargets.protect? src o.root.f o.root.machine o.root.programs o.rows o.root.runtime = some areas) :
    ∃ out, FirstPath.set? src name force = some out ∧ Addition.PathReads src out name force ∧
      ∀ a ∈ areas, a.bytes out = a.bytes src := by
  obtain ⟨out,chosen,path⟩ := Addition.path_from_source gate capacity
  refine ⟨out, FirstPath.prior chosen, path, ?_⟩
  obtain ⟨initial,final,original,ws,d,spans,_,_,_,_,_,_,_,_,_,enrolled,keeps⟩ := path.1
  have eq := Option.some.inj (o.selected.symm.trans initial.selected)
  subst initial
  simp [Addition.enrolled?, Removal.subscribers?, held, Option.bind_eq_some_iff] at enrolled
  obtain ⟨_,⟨objects,_,rfl⟩,_⟩ := enrolled
  exact fun a ha => keeps a (List.mem_append_left _ ha)

private abbrev prefix64 (b : ByteArray) := (Area.mk 0 64).bytes b

private theorem header_of_note {src : ByteArray}
    (h : ResolutionNote.inspect src = .ok readings) : check (prefix64 src) = .ok () := by
  unfold ResolutionNote.inspect ResolutionNote.reading at h
  rw [FirstPathSource.reading_bind] at h
  cases v : check (prefix64 src) with
  | ok u => rfl
  | error e =>
    have failed : (ResolutionNote.sectionDirectory src.size).run.run src = .error e := by
      unfold ResolutionNote.sectionDirectory
      rw [FirstPathSource.reading_bind]
      change ((liftExcept (check (prefix64 src)) >>= _) : Reading _).run.run src = _
      rw [v,FirstPathSource.reading_bind]
      rfl
    rw [failed] at h
    contradiction

private theorem all_formats (o : Removal.Original src) (valid : check (prefix64 src) = .ok ()) :
    (Removal.roots src.size true).run.run src = .ok o.root := by
  have old := o.directory
  unfold Removal.roots at old ⊢
  rw [FirstPathSource.reading_bind] at old ⊢
  change (do let head ← (.ok (prefix64 src) : Except String ByteArray); _) = _ at old ⊢
  simp only [bind, Except.bind] at old ⊢
  cases fmt : editFormat (prefix64 src) <;> simp only [fmt,valid,Bool.false_eq_true,↓reduceIte] at old ⊢
  · contradiction
  · exact old

private theorem nonempty_tag (rows : List Removal.Row) (tables : List ByteArray)
    (reads : Removal.roleNames tag tables rows = some [[name],[name],[name]]) :
    (NeededRead.values rows tag).isEmpty = false := by
  cases empty : NeededRead.values rows tag with
  | cons => rfl
  | nil => cases tables <;> simp [Removal.roleNames,empty,List.mapM_cons,Option.bind_eq_some_iff] at reads

/-- Reopen a changed path and its direct imports with the next operation's all-format
    readers. The target can depend on the elected path and ordered imports. -/
theorem set_from_search (o : Removal.Original src) (request : ByteArray → List ByteArray → ByteArray)
    (original : (Addition.pathSelection force).read o = some [[old],[old],[old]])
    (imports : o.lines = [needs,needs,needs])
    (gate : Addition.changesPath? src (request old needs) force = some true)
    (capacity : Addition.Source src [request old needs] (Addition.pathSelection force))
    (held : RelocationTargets.protect? src o.root.f o.root.machine o.root.programs o.rows o.root.runtime = some areas) :
    ∃ out, set? src (request old needs) force = some out ∧
      PathOperation.input? out = some (some ((Addition.pathSelection force).tag,request old needs,needs,true)) ∧
      Addition.PathReads src out (request old needs) force ∧ ∀ a ∈ areas, a.bytes out = a.bytes src := by
  let name := request old needs
  obtain ⟨out,chosen,h,keeps⟩ := set_from_relocation o gate capacity held
  refine ⟨out,chosen,?_,h,keeps⟩
  have valid := header_of_note h.cache
  obtain ⟨i,f,views,_,_,_,prior,arrived,frame,retained,_⟩ := h.1
  obtain rfl := Option.some.inj (i.selected.symm.trans o.selected)
  have selected : views = [[old],[old],[old]] := Option.some.inj (prior.symm.trans original)
  subst views
  change Removal.roleNames (Addition.pathSelection force).tag f.tables f.rows = some [[name],[name],[name]] at arrived
  let fresh : Removal.Original out true := ⟨f.root,f.rows,f.tables,f.lines,all_formats f valid,f.scan,f.poolRead,f.nameRead⟩
  have elected : (if NeededRead.values f.rows 29 = [] then 15 else 29) = (Addition.pathSelection force).tag := by
    cases force with
    | false =>
      have h : (NeededRead.values f.rows 29).isEmpty = false := nonempty_tag _ _ arrived
      simp_all [Addition.pathSelection,Addition.Selection.tag]
    | true =>
      simp only [Addition.pathSelection,Addition.Selection.pathFrame,Bool.and_eq_true] at frame
      have h : NeededRead.values f.rows 29 = [] := by simpa using frame.1.1
      simp [h,Addition.pathSelection,Addition.Selection.tag]
  simp [PathOperation.input?,fresh.selected,PathOperation.effective?,fresh,retained,imports,elected,arrived,
    PathOperation.common?,guard,name]

/-- An original cached retag uses the same row constructor. Its original note
    trace licenses the concrete bytes and re-elects all the same final notes. -/
theorem retag_from_source (phase : Addition.pathAction? src name force = some .keepNote)
    (capacity : Addition.Source src [name] (Addition.pathSelection force)) :
    ∃ out, set? src name force = some out ∧ Addition.SlotReads src out name force true ∧
      ResolutionNote.state out = ResolutionNote.state src := by
  obtain ⟨out,built⟩ := Option.isSome_iff_exists.mp (Addition.writePath_from (slot := none) capacity)
  exact ⟨out, prior (by simp [Addition.setPath?,phase,built]), out.property, out.property.notes⟩

private theorem same_runpath_rows (rows : List Removal.Row) (absent : NeededRead.values rows 15 = []) :
    Addition.Selection.runpath.rows rows = rows := by
  change rows.map (fun (k, i) => (if k == 15 then 29 else k, i)) = rows
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨k,i⟩ := r
    by_cases h : k = 15
    · simp [NeededRead.values,h] at absent
    · have tail := ih (by simpa [NeededRead.values,h] using absent)
      simpa [h] using congrArg (List.cons (k,i)) tail

/-- Append to a nonempty RUNPATH shared by the three readers. The original resource
    witness supplies a file with the appended path, its dependencies and the enrolled bytes. -/
theorem append_from_source (o : Removal.Original src)
    (fmt : editFormat src = true) (sole : NeededRead.values o.rows 29 = [i])
    (other : NeededRead.values o.rows 15 = []) (cache : ResolutionNote.inspect src = .ok ⟨none,[]⟩)
    (before : Removal.roleNames 29 o.tables o.rows = some [[old],[old],[old]])
    (deps : o.lines = [needs,needs,needs]) (nonempty : old.isEmpty = false)
    (resources : Addition.Source src [SearchPath.append old arg] .runpath)
    (held : RelocationTargets.protect? src o.root.f o.root.machine o.root.programs o.rows o.root.runtime = some areas) :
    Addition.agreedPath? src = some old ∧ ∃ out,
      FirstPath.set? src (SearchPath.append old arg) false = some out ∧
      PathOperation.input? out = some (some (29,SearchPath.append old arg,needs,true)) ∧
      Addition.PathReads src out (SearchPath.append old arg) false ∧ ∀ a ∈ areas, a.bytes out = a.bytes src := by
  have paths : Addition.Selection.runpath.read o = some [[old],[old],[old]] := by
    simpa [Addition.Selection.read,same_runpath_rows o.rows other,Addition.Selection.tag] using before
  have changed : SearchPath.append old arg ≠ old := by
    intro same
    have size := congrArg ByteArray.size same
    simp [SearchPath.append,nonempty] at size
    omega
  constructor
  · simp [Addition.agreedPath?,o.selected,PathOperation.effective?,sole,before,PathOperation.common?,guard]
  · refine FirstPath.set_from_search o (fun p _ => SearchPath.append p arg) (force := false) paths deps ?_ resources held
    have fixed : Addition.Selection.runpath.fixed? o (SearchPath.append old arg) = some false := by
      simp [Addition.Selection.fixed?,paths,Addition.Selection.replace,changed]
    unfold Addition.changesPath? Addition.pathAction?
    generalize hk : (!editFormat src) = k
    have h : k = false := hk ▸ by simp [fmt]
    rw [h]
    rw [o.selected]
    simp [Addition.pathSelection,Addition.Selection.tag,fmt,sole,other,cache,fixed,Except.toOption,Option.attach,guard]

/-- Ordinary mode-only SET from original path readings, table capacity, subscribers
    and NOTE bytes. The returned file plan re-elects both directories and all pools. -/
theorem mixed_mode_from (o : Removal.Original src) (fmt : editFormat src = true)
    (multiple : let here := NeededRead.values o.rows (Addition.pathSelection force).tag
                let other := NeededRead.values o.rows (Addition.pathSelection (!force)).tag
                ¬ (other = [] ∨ (here = [] ∧ other.length = 1)))
    (elected : PathOperation.modeRows? o name (Addition.pathSelection force).tag = some (true,live))
    (fit : (∀ r ∈ live, DynamicRows.Fits o.root.f r) ∧ live.length ≤ o.rows.dropLast.length)
    (d : DynamicRows.Plan := DynamicRows.image o.root.f (o.root.named.file.bytes src) o.rows live)
    (computed : d = DynamicRows.image o.root.f (o.root.named.file.bytes src) o.rows live := by rfl)
    (reads : Removal.key d.after = Removal.key o.rows ∧ Removal.names o.tables d.after = some o.lines)
    (support : o.support? d.after d.bytes false = some areas) (paid : Removal.licensed o d.bytes areas)
    (notes : ∀ a ∈ (ResolutionNote.noteState src.size).spans src, a.stop ≤ src.size)
    (frame : preserves src ((ResolutionNote.noteState src.size).spans src) [(o.root.named.file.pos,d.bytes)]) :
    ∃ p : Removal.FilePlan src false, set? src name force = some p.output ∧ p.input = o ∧
      p.after = d.after ∧ p.raw = d.bytes ∧ p.lines = o.lines ∧ ResolutionNote.state p.output = ResolutionNote.state src ∧
      (Removal.original? p.output).map (fun f => f.tables.map (Dynamic.Named.readPath · f.rows)) =
        some (o.tables.map (Dynamic.Named.readPath · live)) := by
  subst d
  let d := DynamicRows.image o.root.f (o.root.named.file.bytes src) o.rows live
  let p : Removal.FilePlan src false := ⟨o,d.bytes,d.after,(DynamicRows.image_of_values o.scan fit.1 fit.2).2,
    reads.1,o.lines,reads.2,areas,support,paid⟩
  let ws : Writes := [(o.root.named.file.pos,d.bytes)]
  obtain ⟨same,checked⟩ := CacheEdit.retained_from_trace (ws := ws) p.capture.1 notes frame
  refine ⟨p,prior ?_,rfl,rfl,rfl,rfl,same,?_⟩
  · unfold Addition.setPath? Addition.pathAction?
    generalize hk : (!editFormat src) = k
    have h : k = false := hk ▸ by simp [fmt]
    rw [h,o.selected]
    dsimp only [ws,d] at checked
    simp [multiple,elected,PathOperation.modeFile?,Removal.Original.withWire,dite_eq_left fit,
      dite_eq_left reads,Removal.Original.place?,support,paid,checked,Option.attach,p,d] <;> rfl
  · obtain ⟨f,_,rows,tables,_⟩ := p.capture.2.1
    rw [f.selected]
    simp only [Option.map_some,rows,tables]
    change some (o.tables.map (Dynamic.Named.readPath · (live ++ [(0,_)]))) = _
    simp [Dynamic.Named.readPath,Dynamic.Named.electPath,Dynamic.pathRows]

end ElfTheory.FirstPath
