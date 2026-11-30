import ElfTheory.FirstPath
import Editor.SearchPath
import Std.Data.Iterators.Lemmas.Producers.Range

namespace ElfTheory.FirstPath
open Editor Editor.Header Acquisition

private abbrev stage (p : Plan src name role) := emit src p.funding
private abbrev words (p : Plan src name role) := [(p.original.root.named.file.pos,p.raw)]
private abbrev tabs (p : Plan src name role) := p.original.tables.map (FirstPathSource.extend · (indexFor p.original p.pool) name)
private def trace (p : Plan src name role) (g : Removal.Roots) :=
  let b := stage p
  (Removal.roots b.size true).run.spans b ++ (Removal.pools g (Removal.key p.after)).run.spans b ++
    (labelDirectory b.size).run.spans b ++ [p.tailArea] ++ (ResolutionNote.noteState b.size).spans b

/-- Supplies elected from the metadata and payload writes before installing the DYNAMIC tape. -/
def Plan.resources (p : Plan src name role) (g : Removal.Roots) := Id.run do
  let b := stage p
  return (Removal.roots b.size true).run.run b = .ok g ∧
    (Removal.pools g (Removal.key p.after)).run.run b = .ok (tabs p) ∧
    ((labelDirectory b.size).run.run b).toOption = some p.names ∧ p.tailArea.bytes b = p.tail.file.bytes src ∧
    (ResolutionNote.noteState b.size).run b = ResolutionNote.state src ∧
    (trace p g).all (·.stop ≤ b.size) ∧ preserves b (trace p g) (words p) ∧
    p.ready g b.size

theorem Plan.certificate_from_resources (p : Plan src name role) (g : Removal.Roots) (ready : p.resources g) :
    p.certificate?.isSome := by
  obtain ⟨root,pools,labels,tail,note,bounds,keep,paid⟩ := ready
  have eq : p.output = emit (stage p) (words p) := by simp only [Plan.output,Plan.writes,stage,words,emit,List.foldl_append]
  have framed (a : Area) (m : a ∈ trace p g) : a.bytes p.output = a.bytes (stage p) := by
    rw [eq]
    exact OldStorage.emit_keeps _ _ _ _ keep m (of_decide_eq_true <| List.all_eq_true.mp bounds a m)
  have project {α} (q : Query α) (m : q.spans (stage p) ⊆ trace p g) :=
    q.locality (stage p) p.output fun a h => framed a (m h)
  have d := project (Removal.roots (stage p).size true).run (by intro a h; simp [trace,h])
  have t := project (Removal.pools g (Removal.key p.after)).run (by intro a h; simp [trace,h])
  have l := project (labelDirectory (stage p).size).run (by intro a h; simp [trace,h])
  have n := project (ResolutionNote.noteState (stage p).size) (by intro a h; simp [trace,h])
  have last := framed p.tailArea (by simp [trace])
  have full : (View.schedule src p.funding).write (p.original.root.named.file.pos,p.raw) = View.source p.output := by
    simp only [View.schedule_eq,View.write_source,Plan.output,Plan.writes,emit,List.foldl_append,List.foldl_cons,List.foldl_nil]
  let final := (View.schedule src p.funding).write (p.original.root.named.file.pos,p.raw)
  let sz := (View.schedule src p.funding).size
  have size : sz = (stage p).size := by simp only [sz,View.schedule_eq,View.source_size,stage]
  have root' : ((Removal.roots sz true).run.run final).toOption = some g := by
    rw [size,show final = View.source p.output from full,d,root]; rfl
  have pools' : ((Removal.pools g (Removal.key p.after)).run.run final).toOption = some (tabs p) := by
    rw [show final = View.source p.output from full,t,pools]; rfl
  have l' : ((labelDirectory sz).run.run final).toOption = some p.names := by rw [size,show final = View.source p.output from full,l,labels]
  have last' : final.area p.tailArea = p.tail.file.bytes src := by rw [show final = View.source p.output from full,View.area_source,last,tail]
  have n' : (ResolutionNote.noteState sz).run final = ResolutionNote.state src := by rw [size,show final = View.source p.output from full,n,note]
  unfold Plan.certificate?
  have step {α β : Type} {o : Option α} {a : α} {f : α → Option β} (h : o = some a) (h' : (f a).isSome) :
      (o >>= f).isSome := by rw [h]; exact h'
  apply step ((Option.attach_eq_some_iff (x:=⟨g,root'⟩)).mpr root')
  apply step ((Option.attach_eq_some_iff (x:=⟨tabs p,pools'⟩)).mpr pools')
  dsimp only
  split
  · rfl
  · rename_i no
    exact False.elim (no ⟨by change p.ready g sz; rwa [size],l',last',rfl,n'⟩)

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
    {loc : ExtendedLoad.Offer src o.root.programs idx pos (indexFor o pool+name.size+1)} {p : Plan src name role}
    (original : original? src name role = some (o,pool)) (inside : idx < o.root.programs.size)
    (start : position? o pool (indexFor o pool+name.size+1) idx [] inFile = some pos)
    (geometry : ExtendedLoad.offer? src o.root.programs idx pos (indexFor o pool+name.size+1) = some loc)
    (bound : bind? src name o pool loc [] role = some p)
    (paid : p.permitted) (g : Removal.Roots) (source : p.resources g)
    (priorMiss : earlier src name role = none) :
    ∃ q : Plan src name role, named? src name role = some q.output ∧ q.permitted ∧ q.Published := by
  exact named_from original inside (candidate_from start geometry bound paid (p.certificate_from_resources g source)) priorMiss

theorem set_from_original {o : Removal.Original src true} {pool : Entry}
    {loc : ExtendedLoad.Offer src o.root.programs idx pos (indexFor o pool+name.size+1)} {p : Plan src name}
    (original : original? src name = some (o,pool)) (inside : idx < o.root.programs.size)
    (start : position? o pool (indexFor o pool+name.size+1) idx [] inFile = some pos)
    (geometry : ExtendedLoad.offer? src o.root.programs idx pos (indexFor o pool+name.size+1) = some loc)
    (bound : bind? src name o pool loc [] = some p)
    (paid : p.permitted) (g : Removal.Roots) (source : p.resources g)
    (priorMiss : Addition.setPath? src name false = none) :
    ∃ q : Plan src name, set? src name false = some q.output ∧ q.permitted ∧ q.Published := by
  obtain ⟨p,chosen,licensed⟩ := named_from_original original inside start geometry bound paid g source priorMiss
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
    (held : o.root.relocations? src o.rows = some areas) :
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
  · have project {α β} (x : Reading α) (k : α → Reading β) :
        (ExceptT.bind x k).run.run src = (x.run.run src >>= fun y => (k y).run.run src) :=
        FirstPathSource.reading_bind _ _ _
    simp only [project,Bool.true_or,Bool.false_or,ite_true] at old ⊢
    cases g : (Removal.directory (prefix64 src) src.size).run.run src with
    | error e => simp [g,bind,Except.bind] at old
    | ok d =>
      cases present : (d.strings.isSome && d.runtime.isSome) <;> simp [g,present,bind,Except.bind,pure] at old ⊢
      · change Except.error _ = Except.ok _ at old
        contradiction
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
    (held : o.root.relocations? src o.rows = some areas) :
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
    (held : o.root.relocations? src o.rows = some areas) :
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
