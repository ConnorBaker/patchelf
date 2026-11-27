import ResidualPlan
import OccurrenceErase
import ElfTheory.Addition
import LoadRoster

namespace PathTransport
open Editor Editor.Header Editor.ResolutionNote ElfTheory Acquisition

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
  simp [Addition.changesPath?,Addition.pathAction?,Option.attach,f.selected,rows,Addition.Selection.read,tables,here,other,names,change,empty,guard]

deriving instance DecidableEq for Format, Entry
/-- The final dynamic names come from the original rows and three tables. -/
def Published (o : Removal.Original src) (out name : ByteArray) (force : Bool) :=
  ∃ u : Removal.Original out, ∃ before, (Addition.pathSelection force).read o = some before ∧
    Removal.roleNames (Addition.pathSelection force).tag u.tables u.rows =
      some (before.map fun ns => ns.dropLast ++ [name]) ∧
    (Addition.pathSelection force).pathFrame o u.tables u.rows ∧ u.lines = o.lines ∧
    u.root.named.file = o.root.named.file ∧ u.root.runtime.va = o.root.runtime.va ∧
    LoadMapping.agrees o.root.programs u.root.programs

theorem published (kept : OriginalReads o mid) (seen : Addition.SlotReads mid out name force path) :
    Published o out name force := by
  obtain ⟨f,fieldsEq,rows,tables,lines⟩ := kept
  obtain ⟨k,u,b,_,_,_,oldNames,newNames,frame,needed,named,runtime,mapping,_⟩ := seen
  cases Option.some.inj (f.selected.symm.trans k.selected)
  simp only [fields,Prod.mk.injEq] at fieldsEq
  exact ⟨u,b,by simpa only [Addition.Selection.read,rows,tables] using oldNames,
    newNames,by simpa only [Addition.Selection.pathFrame,rows,tables] using frame,needed.trans lines,
    named.trans (congrArg (·.file) fieldsEq.2.1),runtime.trans (congrArg (·.va) fieldsEq.2.2.1),
    by rw [← LoadRoster.agrees_left_eq fieldsEq.2.2.2.2.2.2]; exact mapping⟩


/-- Applying the requested path to this particular residual realizes the original-file
    path observations and retains the exact note product. -/
def Applied (o : Removal.Original src) (mid out name : ByteArray) (force : Bool) :=
  (∃ old, Addition.agreedPath? src = some old ∧ old ≠ name) ∧
    Addition.setPath? mid name force = some out ∧ OccurrenceErase.remaining src = some (state out) ∧
    Published o out name force

theorem from_residual {mid : ByteArray} {o : Removal.Original src} (oldPath : Addition.agreedPath? src = some old)
    (changes : old ≠ name) (read : OccurrenceErase.interpret src = some m)
    (notes : state mid = OccurrenceErase.residual m) (kept : OriginalReads o mid)
    (here : NeededRead.values o.rows (Addition.pathSelection force).tag = [i])
    (other : NeededRead.values o.rows (Addition.pathSelection (!force)).tag = [])
    (names : (Addition.pathSelection force).read o = some [[old],[old],[old]])
    {s : PathFitting.Slot mid name} (fits : Addition.FittingSource force s) :
    Applied o mid (emit mid s.writes) name force := by
  obtain ⟨f,fieldsEq,rows,tables,lines⟩ := kept
  have empty := (state_fst _).symm.trans (congrArg Prod.fst notes)
  have change := changed rows tables here other names changes empty
  obtain ⟨selected,⟨_,applied,seen⟩,_⟩ := Addition.path_fitting_from_source change fits
  cases Option.some.inj (selected.symm.trans applied)
  have residual : OccurrenceErase.remaining src = some (state (emit mid s.writes)) := by
    simp only [OccurrenceErase.remaining,read,Option.map_some,seen.notes,notes]
    rfl
  exact ⟨⟨old,oldPath,changes⟩,selected,residual,published ⟨f,fieldsEq,rows,tables,lines⟩ seen.1⟩

/-- The path and subscriber requirements common to both note interpretations. -/
structure Placement (o : Removal.Original src) (mid name : ByteArray) (force path : Bool) (extra : List Area) where
  slot : PathFitting.Slot mid name
  fits : Addition.SlotSource force path slot
  old : ByteArray
  index : Nat
  original : Addition.agreedPath? src = some old
  changes : old ≠ name
  roots : OriginalReads o mid
  here : NeededRead.values o.rows (Addition.pathSelection force).tag = [index]
  other : NeededRead.values o.rows (Addition.pathSelection (!force)).tag = []
  names : (Addition.pathSelection force).read o = some [[old],[old],[old]]
  kept : ∀ a ∈ extra, a.bytes (emit mid slot.writes) = a.bytes mid

def placement? (o : Removal.Original src) (mid name : ByteArray) (force path : Bool)
    (roots : Option (PLift (OriginalReads o mid)))
    (selectSlot : (b n : ByteArray) → (f : Bool) → Option {s : PathFitting.Slot b n // Addition.SlotSource f path s})
    (extra : List Area) : Option (Placement o mid name force path extra) := do
  let ⟨old,original⟩ ← (Addition.agreedPath? src).attach
  let ⟨kept⟩ ← roots
  let [i] := NeededRead.values o.rows (Addition.pathSelection force).tag | none
  let fit ← selectSlot mid name force
  if h : old ≠ name ∧ NeededRead.values o.rows (Addition.pathSelection force).tag = [i] ∧
      NeededRead.values o.rows (Addition.pathSelection (!force)).tag = [] ∧
      (Addition.pathSelection force).read o = some [[old],[old],[old]] then
    if frame : (∀ a ∈ extra, a.stop ≤ mid.size) ∧ preserves mid extra fit.val.writes then
      return ⟨fit.val,fit.property,old,i,original,h.1,kept,h.2.1,h.2.2.1,h.2.2.2,fun a mem =>
        OldStorage.emit_keeps mid fit.val.writes extra a frame.2 mem (frame.1 a mem)⟩
    else none
  else none

def fittedKeepingAt? (o : Removal.Original src) (mid name : ByteArray) (force : Bool)
    (read : OccurrenceErase.interpret src = some m) (notes : state mid = OccurrenceErase.residual m)
    (roots : Option (PLift (OriginalReads o mid))) (selectSlot := Addition.direct?) (extra : List Area := []) :
    Option {out // Applied o mid out name force ∧ (∃ s : PathFitting.Slot mid name, out = emit mid s.writes) ∧
      ∀ a ∈ extra, a.bytes out = a.bytes mid} := do
  let p ← placement? o mid name force true roots selectSlot extra
  return ⟨emit mid p.slot.writes,from_residual p.original p.changes read notes p.roots
    p.here p.other p.names p.fits,⟨p.slot,rfl⟩,p.kept⟩

def fittedAt? (o : Removal.Original src) (mid name : ByteArray) (force : Bool)
    (read : OccurrenceErase.interpret src = some m) (notes : state mid = OccurrenceErase.residual m)
    (roots : Option (PLift (OriginalReads o mid))) (selectSlot := Addition.direct?) :
    Option {out // Applied o mid out name force ∧ ∃ s : PathFitting.Slot mid name, out = emit mid s.writes} :=
  (fittedKeepingAt? o mid name force read notes roots selectSlot).map fun r => ⟨r.val,r.property.1,r.property.2.1⟩

end PathTransport
