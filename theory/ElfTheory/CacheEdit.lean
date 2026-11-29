import ElfTheory.LoadMapping
import Editor.Window
import ElfTheory.NoteOccurrence
import ElfTheory.Removal
import Editor.ResolutionErase

namespace ElfTheory.CacheEdit
open Editor Editor.Header

def targets (ws : Writes) := ws.map fun (pos,raw) => (⟨pos,raw.size⟩ : Area)

abbrev RetainedSchedule (mid : ByteArray) := {ws : Writes // ResolutionNote.state (emit mid ws) = ResolutionNote.state mid}

def retained? (mid : ByteArray) (ws : Writes) : Option (RetainedSchedule mid) := do
  if h : ResolutionNote.state (View.schedule mid ws) = ResolutionNote.state mid then
    return ⟨ws,by simpa only [View.schedule_eq] using h⟩
  else none

theorem retained_from_trace {mid : ByteArray} {ws : Writes}
    (size : (emit mid ws).size = mid.size)
    (bounded : ∀ a ∈ (ResolutionNote.noteState mid.size).spans mid, a.stop ≤ mid.size)
    (paid : preserves mid ((ResolutionNote.noteState mid.size).spans mid) ws) :
    ∃ h, retained? mid ws = some ⟨ws,h⟩ := by
  have kept := (ResolutionNote.noteState mid.size).locality mid (emit mid ws) fun a m =>
    OldStorage.emit_keeps mid ws _ a paid m (bounded a m)
  have h : ResolutionNote.state (View.schedule mid ws) = ResolutionNote.state mid := by
    simpa only [View.schedule_eq,ResolutionNote.state,View.source_size,size] using kept
  exact ⟨by simpa only [View.schedule_eq] using h,by simp [retained?,h]⟩

abbrev erase? (src : ByteArray) := (ResolutionNote.erasure (fun _ _ _ => .ok []) src).toOption

def invalidateAt? (o : Removal.Original src anyFormat) (schedule : (mid : ByteArray) → Option (RetainedSchedule mid))
    (erased : Option (Writes × List Area)) : Option ByteArray := do
  let (erase,_) ← erased
  let mid := emit src erase
  let target ← OccurrenceErase.remaining src
  guard (ResolutionNote.state (View.schedule src erase) = target)
  let f ← Removal.original? mid anyFormat
  guard (o.rows == f.rows && o.tables == f.tables && o.lines == f.lines &&
    o.root.named.file == f.root.named.file && o.root.runtime.va == f.root.runtime.va &&
    LoadMapping.agrees o.root.programs f.root.programs)
  let edit ← schedule mid
  let ws := erase ++ edit.val
  let spans ← Removal.subscribers? src o.root o.rows (targets ws)
  guard (spans.all (·.stop ≤ src.size) && preserves src spans ws)
  return emit src ws

def invalidateWith? (src : ByteArray) (schedule : (mid : ByteArray) → Option (RetainedSchedule mid))
    (eraseWith : ByteArray → Option (Writes × List Area) := erase?) (anyFormat := false) : Option ByteArray := do
  let o ← Removal.original? src anyFormat
  invalidateAt? o schedule (eraseWith src)

theorem invalidateAt_notes {o : Removal.Original src anyFormat} {schedule : (mid : ByteArray) → Option (RetainedSchedule mid)}
    (selected : invalidateAt? o schedule erased = some out) :
    OccurrenceErase.remaining src = some (ResolutionNote.state out) := by
  unfold invalidateAt? at selected
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at selected
  obtain ⟨⟨e,_⟩,_,⟨t,orig,⟨_,he,⟨_,_,⟨_,_,⟨ws,_,⟨_,_,⟨_,_,ho⟩⟩⟩⟩⟩⟩⟩⟩ := selected
  have eq : ResolutionNote.state (View.schedule src e) = t := by
    by_cases bad : ResolutionNote.state (View.schedule src e) = t
    · exact bad
    · simp [guard,bad] at he
  cases Option.some.inj ho
  have after : ResolutionNote.state (emit (emit src e) ws.val) = t :=
    ws.property.trans (by simpa only [View.schedule_eq] using eq)
  simpa only [emit,List.foldl_append] using orig.trans (congrArg some after.symm)

theorem invalidateWith_notes {schedule : (mid : ByteArray) → Option (RetainedSchedule mid)}
    (selected : invalidateWith? src schedule eraseWith anyFormat = some out) :
    OccurrenceErase.remaining src = some (ResolutionNote.state out) := by
  obtain ⟨_,_,chosen⟩ := Option.bind_eq_some_iff.mp selected
  exact invalidateAt_notes chosen

/-- The elected residual fixes each surviving PT_NOTE width. On the prefix domain,
    retaining both origins and shortening the nominal and memory bounds realizes it. -/
def residualFor? (o : Removal.Original src) (typed : Bool) : Option (Writes × List Area) := do
  let (ws,held) ← erase? src
  let b ← OccurrenceErase.observe? src
  let areas ← Removal.subscribers? src o.root o.rows (targets ws)
  let areas := if typed then areas ++ (o.requirements o.rows).run.spans src ++
    (o.query Removal.associations o.rows).run.spans src else areas
  let named := b.named.file
  let ws := ws.map fun (pos,raw) =>
    if pos != named.pos || raw.size != named.len then (pos,raw) else
    let kept := areas.foldl (init := raw) fun bytes a =>
      let ⟨lo,hi⟩ := Std.Rco.HasRcoIntersection.intersection (pos...named.stop) (a.pos...a.stop)
      if lo < hi then src.copySlice lo bytes (lo-pos) (hi-lo) else bytes
    (pos,kept)
  if ResolutionNote.state (View.schedule src ws) = OccurrenceErase.residual b.meaning then return (ws,held)
  let f := format src
  let widths ← b.programs.mapM fun (p,r,pages) => do
    let rs := pages.map (Option.map Prod.snd)
    if !r.frame.isSome && !rs.any (·.any (·.frame.isSome)) then return []
    if OccurrenceErase.omitCarrier r rs then return [(p.base,⟨Array.replicate (f.stride true) 0⟩)]
    let live := rs.reduceOption.map (·.foreign.size)
    let mem := live.head?.getD p.extent
    guard (live.all (· == mem))
    return [f.putWord p.base (f.rowSize true) r.foreign.size, f.putWord p.base f.memorySize mem]
  let widths := widths.flatten
  let foreign := (b.sectionTable.2.toList.filter (fun s => s.kind != 8 && s.base != b.named.base)).map (·.file)
  guard (preserves src foreign widths)
  return (ws ++ widths,held)

def residualErase? (src : ByteArray) := do residualFor? (← Removal.original? src) false

end ElfTheory.CacheEdit
