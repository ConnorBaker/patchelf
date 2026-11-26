import ResidualFile
import ElfTheory.Addition

namespace ResidualPath
open Editor.Header Editor.ResolutionNote ElfTheory

/-- Only an actual spelling change consumes the resolution cache. An explicit
    byte subscriber is retained across both steps. -/
def set? (src name : ByteArray) (force := false) (keep : List Area := []) : Option ByteArray := do
  guard ((← Addition.agreedPath? src) != name)
  let mid ← ResidualFile.erase? src keep
  let out ← Addition.setPath? mid name force
  guard (keep.all (fun a => a.bytes src == a.bytes out))
  return out

/-- The second resource is on the exact file selected from the original
    bindings. Path observations are relative to that intermediate. -/
theorem from_source (oldPath : Addition.agreedPath? src = some old) (changes : old ≠ name)
    (read : OccurrenceErase.interpret src = some m) (bound : ResidualFile.bind? src m = some p)
    (room : p.capacity src (OccurrenceErase.residual m))
    (selected : Addition.setPath? (emit src p.writes) name force = some out)
    (seen : Addition.PathReads (emit src p.writes) out name force) :
    set? src name force = some out ∧ OccurrenceErase.remaining src = some (state out) := by
  obtain ⟨erase,notes,_⟩ := ResidualFile.from_source read bound room
  exact ⟨by simp [set?,oldPath,changes,erase,selected,guard],
    by simp only [OccurrenceErase.remaining,read,Option.map_some,seen.notes,notes]; rfl⟩

/-- The existing slot and its fitting resource on the original erasure schedule
    imply success of the actual path setter. No candidate output is supplied. -/
theorem from_fitting (oldPath : Addition.agreedPath? src = some old) (changes : old ≠ name)
    (read : OccurrenceErase.interpret src = some m) (bound : ResidualFile.bind? src m = some p)
    (room : p.capacity src (OccurrenceErase.residual m))
    (change : Addition.changesPath? (emit src p.writes) name force = some true)
    {s : PathFitting.Slot (emit src p.writes) name} (fits : Addition.FittingSource force s) :
    let out := emit (emit src p.writes) s.writes
    set? src name force = some out ∧ OccurrenceErase.remaining src = some (state out) ∧
      Addition.PathReads (emit src p.writes) out name force := by
  obtain ⟨selected,⟨_,applied,seen⟩,_⟩ := Addition.path_fitting_from_source change fits
  cases Option.some.inj (selected.symm.trans applied)
  have result := from_source oldPath changes read bound room selected seen
  exact ⟨result.1,result.2,seen⟩

end ResidualPath
