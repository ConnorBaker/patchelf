import ElfTheory.FirstPath
namespace ElfTheory.Neutral
open Editor Editor.Header

-- Every non-dynamic-index consumer sees its original numeric DYNAMIC operand.
def declarations (o : Removal.Original src true) (pool : Entry) (pos va len : Nat) : Writes :=
  let f := o.root.f
  [f.putWord pool.base (f.rowOffset false) pos, f.putWord pool.base (f.rowAddress false) va,
    f.putWord pool.base (f.rowSize false) len] ++ o.rows.zipIdx.filterMap fun ((tag,_),i) =>
      if tag == 5 || tag == 10 then
        some (f.putWord o.root.named.file.pos ((2*i+1)*f.width) (if tag == 5 then va else len))
      else none

def fieldWrites? (o : Removal.Original src true) (pool : Entry) (bytes : ByteArray) (idx pos : Nat) : Option Writes := do
  let g := o.root
  let loc ← FirstPath.existingAt? src g.programs idx pos bytes.size
  let dirs ← [true,false].mapM fun pg => do
    let t ← (tableSpec src pg).toOption
    pure (Area.mk t.pos (t.stride*t.count))
  let segments := g.programs.toList.filterMap fun s => if [1,6].contains s.kind then none else some s.file
  let symbols ← (Dynamic.sectionSymbolFields src g.sections pool g.named.info loc.va bytes.size
    (⟨0,g.f.headerSize⟩ :: dirs ++ segments)).toOption
  return declarations o pool pos loc.va bytes.size ++ symbols ++ [(pos,bytes)]

structure Stage (src : ByteArray) where
  writes : Writes
  held : List Area
  installed : FirstPathSource.layout src.size writes = some src.size
  agrees : preserves src held writes

theorem Stage.reads (s : Stage src) : (emit src s.writes).size = src.size ∧
    ∀ w ∈ s.writes, (Area.mk w.1 w.2.size).bytes (emit src s.writes) = w.2 :=
  FirstPathSource.installed src s.writes s.installed

theorem Stage.keeps (s : Stage src) (mem : a ∈ s.held) (old : a.stop ≤ src.size) :
    a.bytes (emit src s.writes) = a.bytes src := OldStorage.emit_keeps _ _ _ _ s.agrees mem old

def at? (allow : Area → Bool) (o : Removal.Original src true) (pool : Entry) (bytes : ByteArray) (held : List Area)
    (idx pos : Nat) : Option (Stage src) := do
  guard (allow ⟨pos,bytes.size⟩)
  let ws ← fieldWrites? o pool bytes idx pos
  if cap : FirstPathSource.layout src.size ws = some src.size ∧ preserves src held ws then
    return ⟨ws,held,cap.1,cap.2⟩
  else none

def forLoad (allow : Area → Bool) (o : Removal.Original src true) (pool : Entry) (bytes : ByteArray) (extra : List Area)
    (idx : Nat) : Option (Stage src) := do
  let r ← FirstPath.room? o pool [] idx
  ExistingBytes.find? src bytes r.window pool.alignment r.occupied (extra ++ r.held)
    (at? allow o pool bytes (extra ++ r.held) idx)

theorem forLoad_from (allow : Area → Bool) (o : Removal.Original src true) (pool : Entry) (bytes : ByteArray)
    (room : FirstPath.room? o pool [] idx = some r) (positive : 0 < bytes.size)
    (span : r.window.pos ≤ pos ∧ pos + bytes.size ≤ min r.window.stop src.size)
    (align : pos % max pool.alignment 1 = 0)
    (free : ∀ a ∈ r.occupied, a.overlaps ⟨pos,bytes.size⟩ = false)
    (agree : preserves src (extra ++ r.held) [(pos,bytes)] = true)
    (authorized : allow ⟨pos,bytes.size⟩ = true) (fields : fieldWrites? o pool bytes idx pos = some ws)
    (size : FirstPathSource.layout src.size ws = some src.size)
    (keeps : preserves src (extra ++ r.held) ws = true) : (forLoad allow o pool bytes extra idx).isSome := by
  simp only [forLoad,room]
  apply ExistingBytes.find_of positive span align free agree
  simp [at?,authorized,fields,size,keeps,guard]

def supply? (allow : Area → Bool) (extra : List Area) (src : ByteArray) (ns : List ByteArray) (_ : Bool) : Option Writes := do
  let o ← Removal.original? src true
  let p ← o.root.sections[o.root.named.info]?
  let bytes ← Addition.packed? (p.file.bytes src) ns
  return (← (List.range o.root.programs.size).findSome? (forLoad allow o p bytes extra)).writes

theorem supply_from (allow : Area → Bool) {o : Removal.Original src true} (reader : Removal.original? src true = some o)
    (pool : o.root.sections[o.root.named.info]? = some p)
    (pack : Addition.packed? (p.file.bytes src) ns = some bytes) (idxIn : idx < o.root.programs.size)
    (room : (forLoad allow o p bytes extra idx).isSome) : (supply? allow extra src ns how).isSome := by
  have ok := List.findSome?_isSome_iff.mpr ⟨idx,List.mem_range.mpr idxIn,room⟩
  obtain ⟨choice,selected⟩ := Option.isSome_iff_exists.mp ok
  simp [supply?,reader,pool,pack,selected]

def writes (p : Addition.Plan src ns role) : Writes :=
  p.input.stage ++ [(p.input.bound.root.named.file.pos,p.input.raw)]

def publish? (allow : Area → Bool) (src : ByteArray) (ns : List ByteArray) (role : Addition.Selection) (extra : List Area) :=
  (Addition.withPool? (supply? allow extra) src ns role).filter fun p => preserves src extra (writes p)

def run? (allow : Area → Bool) (src name : ByteArray) (s : Addition.Selection) (extra : List Area := []) :=
  (publish? allow src [name] s extra).map (·.rows.output)

theorem published (h : publish? allow src ns role extra = some p) :
    p.rows.output.size = src.size ∧
    Removal.observe p.rows.output = some (p.input.after,p.rows.lines) ∧
    (∃ o : Removal.Original p.rows.output, Removal.original? p.rows.output = some o ∧
      Removal.roleNames role.tag o.tables o.rows = some (p.input.before.map (role.replace (Addition.ordered ns)))) ∧
    ∀ a ∈ extra, a.stop ≤ src.size → a.bytes p.rows.output = a.bytes src := by
  have ok := (Option.filter_eq_some_iff.mp h).2
  obtain ⟨size,_,seen,_⟩ := p.rows.realizes
  obtain ⟨_,⟨fresh,_,rows,tables,_⟩,_⟩ := p.rows.capture
  refine ⟨size.trans p.input.sized,p.resultRows ▸ seen,⟨fresh,fresh.selected,?_⟩,?_⟩
  · simpa only [tables,rows,p.located,p.resultRows] using p.input.selected
  intro a mem bound
  have keep := OldStorage.emit_keeps src (writes p) extra a ok mem bound
  simpa only [writes,Header.emit,List.foldl_append,Removal.FilePlan.output,p.located,p.encoded] using keep

end ElfTheory.Neutral
