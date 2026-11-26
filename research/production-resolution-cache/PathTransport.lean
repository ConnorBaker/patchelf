import ResidualPath
import PathPublication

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

abbrev Result (o : Removal.Original src) (out name : ByteArray) (force : Bool) :=
  ResidualPath.set? src name force = some out ∧ OccurrenceErase.remaining src = some (state out) ∧
    Published o out name force

private theorem legacy_result {o : Removal.Original src} {mid : ByteArray} (erased : ResidualFile.erase? src = some mid)
    (h : Applied o mid out name force) : Result o out name force := by
  obtain ⟨⟨old,original,changes⟩,actual,residual,seen⟩ := h
  exact ⟨by simp [ResidualPath.set?,original,changes,erased,actual,guard],residual,seen⟩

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
  obtain ⟨erased,notes,_⟩ := ResidualFile.from_source read bound room
  exact legacy_result erased (from_residual oldPath changes read notes kept here other names fits)

/-- The sole second-stage resource is acquired on the emitted intermediate.
    Both the requested and retained dynamic readings come from the source. -/
def fitted? (o : Removal.Original src) (name : ByteArray) (force : Bool)
    (read : OccurrenceErase.interpret src = some m) (bound : ResidualFile.bind? src m = some p)
    (room : p.capacity src (OccurrenceErase.residual m))
    (roots := receipt? o p room.1) (selectSlot := Addition.direct?) : Option {out // Result o out name force} := do
  have ⟨erased,notes,_⟩ := ResidualFile.from_source read bound room
  let result ← fittedAt? o (emit src p.writes) name force read notes roots selectSlot
  return ⟨result.val,legacy_result erased result.property.1⟩

end PathTransport
