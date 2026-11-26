import ResidualPath
import LoadRoster

namespace PathTransport
open Editor Editor.Header Editor.ResolutionNote ElfTheory Acquisition

/-- The ordinary root reader visits label slices in the original section-name
    pool. A blanked section can additionally present the spelling at index zero. -/
def directoryClaims (src : ByteArray) (o : Removal.Original src) (p : ResidualFile.Plan) :=
  let zero := ((Section.stringTable ((Area.mk 0 64).bytes src) o.root.sections).toOption.toList).flatMap
    fun s => [".dynamic",".dynstr"].map fun n : String => Area.mk s.file.pos (n.toUTF8.size+1)
  let trace := (Removal.roots src.size).run.spans src ++ zero
  p.writes.map (fun w => (ResidualFile.site w,w.2)) ++
    (trace.filter fun a => a.stop ≤ src.size && preserves src [a] p.writes).map (fun a => (a,a.bytes src))

private theorem directory {o : Removal.Original src} (p : ResidualFile.Plan) (room : p.room src)
    (read : ResidualFile.answer (directoryClaims src o p) (Removal.roots src.size).run = some (.ok g)) :
    (Removal.roots (emit src p.writes).size).run.run (emit src p.writes) = .ok g := by
  obtain ⟨size,written,_⟩ := p.from_room room
  rw [size]
  apply ResidualFile.answer_sound _ _ _ _ read
  intro pair mem
  simp only [directoryClaims,List.mem_append,List.mem_map,List.mem_filter] at mem
  rcases mem with ⟨w,inWrites,rfl⟩ | ⟨a,⟨_,ok⟩,rfl⟩
  · exact written w inWrites
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨atEnd,kept⟩ := ok
    exact OldStorage.emit_keeps src p.writes [a] a kept (by simp) atEnd

abbrev fields (g : Removal.Roots) :=
  (g.f,g.named,g.runtime,g.strings,g.linked,g.pages,LoadRoster.loads g.programs)

private theorem samePools {g k : Removal.Roots} (eq : fields g = fields k) (rs : List Removal.Row) :
    Removal.pools g rs = Removal.pools k rs := by
  simp only [fields,Prod.mk.injEq] at eq
  obtain ⟨_,_,_,strings,linked,pages,loads⟩ := eq
  have mapping (va len : Nat) : NeededRead.mapped g.programs va len g.pages =
      NeededRead.mapped k.programs va len k.pages := by rw [pages,LoadRoster.mapped_eq loads]
  simp only [Removal.pools,strings,linked,mapping]

def payloads (o : Removal.Original src) :=
  o.root.named.file :: (Removal.pools o.root (Removal.key o.rows)).run.spans src

abbrev OriginalReads (o : Removal.Original src) (mid : ByteArray) :=
  ∃ f : Removal.Original mid, fields f.root = fields o.root ∧ f.rows = o.rows ∧
    f.tables = o.tables ∧ f.lines = o.lines

/-- The original DYNAMIC rows and all three bounded string tables determine
    every indexed name role again on the exact projection. -/
theorem from_directory {o : Removal.Original src} (p : ResidualFile.Plan)
    (read : (Removal.roots (emit src p.writes).size).run.run (emit src p.writes) = .ok g)
    (eq : fields g = fields o.root)
    (licensed : ∀ a ∈ payloads o, a.stop ≤ src.size) (frame : preserves src (payloads o) p.writes) :
    OriginalReads o (emit src p.writes) := by
  have keep := fun a h => OldStorage.emit_keeps src p.writes (payloads o) a frame h (licensed a h)
  have fs := eq
  simp only [fields,Prod.mk.injEq] at fs
  obtain ⟨fmt,named,_⟩ := fs
  refine ⟨⟨g,o.rows,o.tables,o.lines,read,?_,?_,o.nameRead⟩,eq,rfl,rfl,rfl⟩
  · rw [fmt,named,keep _ (by simp [payloads])]
    exact o.scan
  · rw [samePools eq,Query.locality _ src _ fun a h => keep a (List.mem_cons_of_mem _ h)]
    exact o.poolRead

/-- Mode, index and old spellings are read on the source. The cache component
    follows from the erasure law. No intermediate path decision is required. -/
theorem changed {o : Removal.Original src} {f : Removal.Original mid}
    (rows : f.rows = o.rows) (tables : f.tables = o.tables)
    (here : NeededRead.values o.rows (Addition.pathSelection force).tag = [i])
    (other : NeededRead.values o.rows (Addition.pathSelection (!force)).tag = [])
    (names : (Addition.pathSelection force).read o = some [[old],[old],[old]]) (change : old ≠ name)
    (empty : (inspect mid).toOption = some ⟨none,[]⟩) :
    Addition.changesPath? mid name force = some true := by
  simp only [Addition.Selection.read] at names
  simp [Addition.changesPath?,f.selected,rows,Addition.Selection.read,tables,here,other,names,change,empty,guard]

deriving instance DecidableEq for Format, Entry
local instance (g k : Removal.Roots) : Decidable (fields g = fields k) := by
  simp only [fields,Prod.mk.injEq]
  infer_instance

/-- The receipt runs on prescribed directory bytes and retained input slices.
    Its successful branch constructs the three-pool and name equalities. -/
def receipt? (o : Removal.Original src) (p : ResidualFile.Plan) (room : p.room src) :
    Option (PLift (OriginalReads o (emit src p.writes))) :=
  match hr : ResidualFile.answer (directoryClaims src o p) (Removal.roots src.size).run with
  | some (.ok g) =>
    if h : fields g = fields o.root ∧ (payloads o).all (fun a => a.stop ≤ src.size) ∧ preserves src (payloads o) p.writes then
      some ⟨from_directory p (directory p room hr) h.1
        (by simpa only [List.all_eq_true,decide_eq_true_eq] using h.2.1) h.2.2⟩
    else none
  | _ => none

/-- The final dynamic names come from the original rows and three tables. -/
def Published (o : Removal.Original src) (out name : ByteArray) (force : Bool) :=
  ∃ u : Removal.Original out, ∃ before, (Addition.pathSelection force).read o = some before ∧
    Removal.roleNames (Addition.pathSelection force).tag u.tables u.rows =
      some (before.map fun ns => ns.dropLast ++ [name]) ∧
    (Addition.pathSelection force).pathFrame o u.tables u.rows ∧ u.lines = o.lines ∧
    u.root.named.file = o.root.named.file ∧ u.root.runtime.va = o.root.runtime.va ∧
    LoadMapping.agrees o.root.programs u.root.programs

theorem path_from_original {o : Removal.Original src}
    (oldPath : Addition.agreedPath? src = some old) (changes : old ≠ name)
    (read : OccurrenceErase.interpret src = some m) (bound : ResidualFile.bind? src m = some p)
    (room : p.capacity src (OccurrenceErase.residual m)) (kept : OriginalReads o (emit src p.writes))
    (here : NeededRead.values o.rows (Addition.pathSelection force).tag = [i])
    (other : NeededRead.values o.rows (Addition.pathSelection (!force)).tag = [])
    (names : (Addition.pathSelection force).read o = some [[old],[old],[old]])
    {s : PathFitting.Slot (emit src p.writes) name} (fits : Addition.FittingSource force s) :
    let out := emit (emit src p.writes) s.writes
    ResidualPath.set? src name force = some out ∧ OccurrenceErase.remaining src = some (state out) ∧
      Published o out name force := by
  obtain ⟨f,fieldsEq,rows,tables,lines⟩ := kept
  have notes := (ResidualFile.from_source read bound room).2.1
  have empty := (state_fst _).symm.trans (congrArg Prod.fst notes)
  have change := changed rows tables here other names changes empty
  obtain ⟨selected,residual,seen⟩ := ResidualPath.from_fitting oldPath changes read bound room change fits
  obtain ⟨k,u,b,_,_,_,oldNames,newNames,frame,needed,named,runtime,mapping,_⟩ := seen
  cases Option.some.inj (f.selected.symm.trans k.selected)
  simp only [fields,Prod.mk.injEq] at fieldsEq
  exact ⟨selected,residual,u,b,by simpa only [Addition.Selection.read,rows,tables] using oldNames,
    newNames,by simpa only [Addition.Selection.pathFrame,rows,tables] using frame,needed.trans lines,
    named.trans (congrArg (·.file) fieldsEq.2.1),runtime.trans (congrArg (·.va) fieldsEq.2.2.1),
    by rw [← LoadRoster.agrees_left_eq fieldsEq.2.2.2.2.2.2]; exact mapping⟩

abbrev Result (o : Removal.Original src) (out name : ByteArray) (force : Bool) :=
  ResidualPath.set? src name force = some out ∧ OccurrenceErase.remaining src = some (state out) ∧
    Published o out name force

/-- The sole second-stage resource is acquired on the emitted intermediate.
    Both the requested and retained dynamic readings come from the source. -/
def fitted? (o : Removal.Original src) (name : ByteArray) (force : Bool)
    (read : OccurrenceErase.interpret src = some m) (bound : ResidualFile.bind? src m = some p)
    (room : p.capacity src (OccurrenceErase.residual m))
    (roots := receipt? o p room.1) (selectSlot := Addition.direct?) : Option {out // Result o out name force} := do
  let ⟨old,original⟩ ← (Addition.agreedPath? src).attach
  let ⟨kept⟩ ← roots
  let [i] := NeededRead.values o.rows (Addition.pathSelection force).tag | none
  let mid := emit src p.writes
  let fit ← selectSlot mid name force
  if h : old ≠ name ∧ NeededRead.values o.rows (Addition.pathSelection force).tag = [i] ∧
      NeededRead.values o.rows (Addition.pathSelection (!force)).tag = [] ∧
      (Addition.pathSelection force).read o = some [[old],[old],[old]] then
    return ⟨emit mid fit.val.writes,path_from_original original h.1 read bound room kept
      h.2.1 h.2.2.1 h.2.2.2 fit.property⟩
  else none

end PathTransport
