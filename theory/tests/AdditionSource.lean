import ElfTheory.FirstPathPublication
import Editor.SearchPath

open ElfTheory Editor.Header
/-- Build the original-file witness before publishing either table. -/
def fromFile (src : ByteArray) (requests : List ByteArray) (which := Addition.Selection.needed) (originalNotes := false) (initial : Option Removal.NameFields := none) : Option (PLift (Addition.Source src requests which initial)) :=
  [.inPlace,.relocated,.fitting].findSome? fun how => do
    let ⟨i,binding⟩ ← (Addition.input? src requests how which initial).attach
    let ws := i.stage ++ [(i.bound.root.named.file.pos,i.raw)]
    let qualification : Option {xs // i.protection? = some xs} := if !originalNotes then i.protection?.attach else do
      if path : which.isPath then
        let notes := (Editor.ResolutionNote.noteState src.size).spans src
        let ⟨xs,other⟩ ← (Addition.enrolled? i.original i.after ws false false false).attach
        if h : (View.schedule src ws).size = src.size ∧ (∀ a ∈ notes, a.stop ≤ src.size) ∧ preserves src notes ws then
          have size : (emit src ws).size = src.size := by simpa only [View.schedule_eq,View.source_size] using h.1
          return ⟨xs,by
            unfold Addition.Input.protection?
            rw [path]
            exact Addition.enrolled_of_trace i.original i.after ws size h.2.1 h.2.2 other⟩
        else none
      else none
    let ⟨spans,original⟩ ← qualification
    let ⟨extra,support⟩ ← (i.bound.support? i.after i.raw (!which.isPath)).attach
    if resources : ((∀ a ∈ spans, a.stop ≤ src.size) ∧ preserves src spans ws) ∧
        Removal.licensed i.bound i.raw extra then
      return ⟨how,i,spans,extra,binding,original,resources.1,support,resources.2⟩
    else none

/-- Decide the scalar resources from the original bounded readings, independently
    of the assignment, row writer and file planner. -/
def residentFile (src : ByteArray) (name : ByteArray) (s : Addition.Selection) : Option Unit := do
  let o ← Removal.original? src
  let held ← Removal.protected? src o.root o.rows o.rows
  let gs : List Addition.Goal := s.replace [.inr name] ((NeededRead.values (s.rows o.rows) s.tag).map Sum.inl)
  let _ ← s.read o
  if h : ∀ x ∈ gs.zipIdx, ∃ i ∈ List.range (o.tables.headD .empty).size,
      (∀ t ∈ o.tables, Indirect.spelling t i = some (Addition.meaning t x.1)) ∧
      Addition.wordFits src held o.root.f (s.word o x.2) i then
    have _ := Addition.assign_of_resident (j := 0) (by simpa using h)
    return ()
  else none

private def pathSource (src name : ByteArray) (force : Bool) : UInt32 :=
  match gate : Addition.changesPath? src name force with
  | some false => have _ := Addition.path_unchanged gate; 0
  | some true =>
    match fromFile src [name] (Addition.pathSelection force) with
    | some w => have _ := Addition.path_from_source gate w.down; 0
    | none => 1
  | none =>
    if phase : Addition.pathAction? src name force = some .keepNote then
      match fromFile src [name] (Addition.pathSelection force) true with
      | some w => have _ := FirstPath.retag_from_source phase w.down; 0
      | none => 1
    else 1

/-- Reconstruct SHRINK's resource and the final reading from this original alone.
    The caller supplies the successful provider opens in a stable filesystem. -/
private def searchSource (src : ByteArray) (allowed : String) (found : List String) : Option ByteArray := do
  let some (_,old,needs,true) ← PathOperation.input? src | none
  let o ← Removal.original? src
  let prefixes := Editor.SearchPath.components allowed.toUTF8
  let target := fun path ns => Editor.SearchPath.shrink (m := Id) ((found.map String.toUTF8).contains ·) path ns prefixes
  let name := target old needs
  let ⟨_,held⟩ ← (RelocationTargets.protect? src o.root.f o.root.machine o.root.programs o.rows o.root.runtime).attach
  let resource ← fromFile src [name] .runpath
  if h : Addition.Selection.runpath.read o = some [[old],[old],[old]] ∧ o.lines = [needs,needs,needs] ∧
      Addition.changesPath? src name false = some true then
    have _ := FirstPath.set_from_search (force := false) o target h.1 h.2.1 h.2.2 resource.down held
    return name
  else none

/-- The exact retag keeps every parsed and opaque NOTE. The blanket section-storage
    license still vetoes the single changed byte in an unused section-name prefix. -/
private def labelVeto (src out : ByteArray) : Option Unit := do
  let i ← Addition.input? src ["A".toUTF8] .inPlace .runpath
  let writes := [(i.bound.root.named.file.pos,i.raw)]
  guard (i.stage.isEmpty && emit src writes == out)
  let labels := (← (Editor.Section.stringTable src i.original.root.sections).toOption).file
  let rejects := fun (areas : List Area) => areas.filter fun a => !preserves src [a] writes
  let trace := (Editor.ResolutionNote.noteState src.size).spans src
  guard (Editor.ResolutionNote.state src == Editor.ResolutionNote.state out && rejects trace == [labels])
  let enrolled ← i.protection?
  let extra ← i.bound.support? i.after i.raw false
  guard ((rejects (enrolled ++ i.bound.routing)).isEmpty && rejects extra == [labels] &&
    !Removal.licensed i.bound i.raw extra)

open Editor
private theorem ok {x : Except String α} (h : x.toOption = some y) : x = .ok y := by cases x <;> simp_all [Except.toOption]
/-- Certify the prospective erasure and the actual winning row schedule from the source alone. -/
private def cachedSource (src : ByteArray) (ns : List ByteArray) : Option (Bool × PLift (∃ out, Addition.addWithCache? src ns = some out ∧
    OccurrenceErase.remaining src = some (ResolutionNote.state out))) := do
  let o ← Removal.original? src
  let ⟨(e,_),er⟩ ← (CacheEdit.residualFor? o true).attach
  let mid := emit src e
  let f ← Removal.original? mid
  let cap ← fromFile mid ns (initial := some o.nameFields)
  let ⟨p,win⟩ ← (Addition.prepare? mid ns (initial := some o.nameFields)).attach
  let ws := e ++ p.input.writes
  let ⟨areas,sites⟩ ← (Removal.subscribers? src o.root o.rows (Addition.targets ws)).attach
  let ⟨cache,inspected⟩ ← (ResolutionNote.inspect src).toOption.attach
  let ⟨target,read⟩ ← (OccurrenceErase.remaining src).attach
  if active : ns.isEmpty = false ∧ ¬ (cache.named = none ∧ cache.runtime = []) then
    if agrees : target = ResolutionNote.state (View.schedule src e) then
      if link : o.rows = f.rows ∧ o.tables = f.tables ∧ o.lines = f.lines ∧ o.root.named.file = f.root.named.file ∧
          o.root.runtime.va = f.root.runtime.va ∧ LoadMapping.agrees o.root.programs f.root.programs then
        if paid : (o.supplies Removal.associations p.rows ws ∧ o.supplies Removal.versionRequirements p.rows ws ∧
            ResolutionNote.state (View.schedule mid p.input.writes) = ResolutionNote.state mid) ∧
            (∀ a ∈ areas, a.stop ≤ src.size) ∧ preserves src areas ws then
          let rawNotes := (ResolutionNote.noteState mid.size).spans mid
          return (preserves mid rawNotes p.input.writes, ⟨by
            have cert := Addition.add_cached_from o active.1 (ok inspected) active.2 e er (read.trans (congrArg some agrees)) f
              link.1 link.2.1 link.2.2.1 link.2.2.2.1 link.2.2.2.2.1 link.2.2.2.2.2 cap.down (by
                intro q selected
                cases Option.some.inj (win.symm.trans selected)
                exact ⟨paid.1.1,paid.1.2.1,paid.1.2.2,areas,sites,paid.2⟩)
            obtain ⟨out,_,_,_,chosen,_,_,notes,_⟩ := cert
            exact ⟨out,chosen,notes⟩⟩)
        else none
      else none
    else none
  else none

private def appendSource (src arg : ByteArray) : Option (Nat × List Area) := do
  let some (some old) := (Dynamic.Named.path? src).toOption | none
  let some o := Removal.original? src | none
  let [i] := NeededRead.values o.rows 29 | none
  let some needs := o.lines.head? | none
  let some ⟨areas,held⟩ := (RelocationTargets.protect? src o.root.f o.root.machine o.root.programs o.rows o.root.runtime).attach | none
  let some ⟨resources⟩ := fromFile src [SearchPath.append old arg] .runpath | none
  if h : editFormat src = true ∧ NeededRead.values o.rows 29 = [i] ∧ NeededRead.values o.rows 15 = [] ∧
       (ResolutionNote.inspect src).toOption = some (ResolutionNote.Views.mk none []) ∧
       Removal.roleNames 29 o.tables o.rows = some [[old],[old],[old]] ∧ o.lines = [needs,needs,needs] ∧ old.isEmpty = false then
    have _ := FirstPath.append_from_source o h.1 h.2.1 h.2.2.1 (ok h.2.2.2.1) h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2 resources held
    let i ← Addition.input? src [SearchPath.append old arg] .relocated .runpath
    let trace := (ResolutionNote.noteState src.size).spans src
    return (areas.length,trace.eraseDups.filter (fun a => !preserves src [a] i.writes))
  else none

/-- Check the sufficient grant before writing the final DYNAMIC row. -/
private def firstNameSource (src name : ByteArray) (role : FirstPathSource.Role) : Option Unit := do
  let ⟨(o,pool),selected⟩ ← (FirstPath.original? src name role).attach
  if prior : FirstPath.earlier src name role = none then
    let width := FirstPath.indexFor o pool + name.size + 1
    [false,true].findSome? fun inFile =>
      (List.range o.root.programs.size).attach.findSome? fun ⟨i,member⟩ => do
        let ⟨pos,start⟩ ← (FirstPath.position? o pool width i [] inFile).attach
        let ⟨loc,geom⟩ ← (ExtendedLoad.offer? src o.root.programs i pos width).attach
        let ⟨p,bound⟩ ← (FirstPath.bind? src name o pool loc [] role).attach
        let base := emit src p.funding
        let ⟨g,read⟩ ← ((Removal.roots base.size true).run.run base).toOption.attach
        letI : Decidable (p.resources g) := by
          dsimp only [FirstPath.Plan.resources,Id.run]
          rw [ok read,eq_self, true_and]
          repeat' refine @instDecidableAnd _ _ ?_ ?_
          all_goals first | infer_instance | exact decidable_of_iff (_ = some _) ⟨ok,congrArg Except.toOption⟩
        if grant : p.permitted ∧ p.resources g then
          have _ := FirstPath.named_from_original selected (List.mem_range.mp member) start geom bound grant.1 g grant.2 prior
          return ()
        else none
  else none

def main : List String → IO UInt32
  | [mode@"--first-runpath",name,file] | [mode@"--first-soname",name,file] => do
    let role := if mode == "--first-soname" then FirstPathSource.Role.soname else .path
    return if (firstNameSource (← IO.FS.readBinFile file) name.toUTF8 role).isSome then 0 else 1
  | ["--append",file,arg] => do
    let some (n,raw) := appendSource (← IO.FS.readBinFile file) arg.toUTF8 | return 1
    IO.println s!"original relocation areas={n}; changed original NOTE trace spans={raw.map (fun a => (a.pos,a.len))}"
    return 0
  | "--cached-add" :: file :: names => do
    let some (raw,_) := cachedSource (← IO.FS.readBinFile file) (names.map String.toUTF8) | return 1
    IO.println s!"original NOTE trace bytes retained: {raw}"
    return 0
  | ["--label-trace",original,manual] => do
    return if (labelVeto (← IO.FS.readBinFile original) (← IO.FS.readBinFile manual)).isSome then 0 else 1
  | "--shrink" :: file :: allowed :: found => do
    let some path := searchSource (← IO.FS.readBinFile file) allowed found | return 1
    (← IO.getStdout).write (path.push 10)
    return 0
  | [mode@"--resident-set", name, file] | [mode@"--resident-add", name, file] => do
    return if (residentFile (← IO.FS.readBinFile file) name.toUTF8
      (if mode == "--resident-set" then .soname else .needed)).isSome then 0 else 1
  | [mode@"--fitting-runpath",name,file] | [mode@"--fitting-rpath",name,file] => do
    let src ← IO.FS.readBinFile file
    let force := mode == "--fitting-rpath"
    let s := Addition.pathSelection force
    let some o := Removal.original? src | return 1
    let some ⟨slot,acquire⟩ := (PathFitting.acquire? src o s.tag name.toUTF8).attach | return 1
    let some ⟨spans,seen⟩ := (Addition.enrolled? o o.rows slot.writes true).attach | return 2
    if paid : Addition.Ready force o slot spans then
      if changed : Addition.changesPath? src name.toUTF8 force = some true then
        have _ := Addition.path_fitting_from_source changed (show Addition.FittingSource force slot from ⟨o,spans,acquire,seen,paid⟩)
        IO.println s!"original offset {slot.pos}, old width {slot.old.size}, writable prefix {slot.free}"
        return 0
    return 1
  | [mode@"--resident-runpath",name,file] | [mode@"--resident-rpath",name,file] => do
    return if (residentFile (← IO.FS.readBinFile file) name.toUTF8
      (Addition.pathSelection (mode == "--resident-rpath"))).isSome then 0 else 1
  | ["--set-rpath",name,file] => return pathSource (← IO.FS.readBinFile file) name.toUTF8 false
  | ["--force-rpath","--set-rpath",name,file] => return pathSource (← IO.FS.readBinFile file) name.toUTF8 true
  | ["--set-soname", name, file] => do
    let src ← IO.FS.readBinFile file
    let value := name.toUTF8
    match gate : Addition.changesSoname? src value with
    | some false => have _ := Addition.soname_unchanged gate; return 0
    | some true =>
      let some w := fromFile src [value] .soname | return 1
      have _ := Addition.soname_from_source gate w.down
      return 0
    | none => return 1
  | file :: words => do
    let src ← IO.FS.readBinFile file
    let ns := words.map String.toUTF8
    let some witness := fromFile src ns | return 1
    let some ⟨p,chosen⟩ := (Addition.prepare? src ns).attach | return 1
    if h : ns.isEmpty || (p.input.original.supplies Removal.associations p.rows p.input.writes &&
        p.input.original.supplies Removal.versionRequirements p.rows p.input.writes) then
      have _ := Addition.from_source witness.down (by
        intro q winner active
        cases Option.some.inj (chosen.symm.trans winner)
        simpa only [active,Bool.false_or,Bool.and_eq_true] using h)
      return 0
    return 1
  | _ => return 2

/-- String-pool acquisition observes the address and size independently at any row position. -/
example (before after : List Removal.Row) (address size : Nat) :
    Removal.key (before ++ (5,address) :: (10,size) :: after) =
      Removal.key (before ++ (10,size) :: (5,address) :: after) := by
  simp [Removal.key, NeededRead.values, List.filterMap_append]
