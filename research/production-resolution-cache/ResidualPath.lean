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

def Effect (src mid name : ByteArray) (force : Bool) :=
  ∃ out, set? src name force = some out ∧ OccurrenceErase.remaining src = some (state out) ∧
    Addition.PathReads mid out name force

/-- The second resource is on the exact file selected from the original
    bindings. Path observations are relative to that intermediate. -/
theorem from_source (oldPath : Addition.agreedPath? src = some old) (changes : old ≠ name)
    (read : OccurrenceErase.interpret src = some m) (bound : ResidualFile.bind? src m = some p)
    (room : p.capacity src (OccurrenceErase.residual m))
    (path : Addition.PathEffect (emit src p.writes) name force) :
    Effect src (emit src p.writes) name force := by
  obtain ⟨erase,notes,_⟩ := ResidualFile.from_source read bound room
  obtain ⟨out,selected,seen⟩ := path
  exact ⟨out,by simp [set?,oldPath,changes,erase,selected,guard],
    by simp only [OccurrenceErase.remaining,read,Option.map_some,seen.notes,notes]; rfl,seen⟩

/-- The existing slot and its fitting resource on the original erasure schedule
    imply success of the actual path setter. No candidate output is supplied. -/
theorem from_fitting (oldPath : Addition.agreedPath? src = some old) (changes : old ≠ name)
    (read : OccurrenceErase.interpret src = some m) (bound : ResidualFile.bind? src m = some p)
    (room : p.capacity src (OccurrenceErase.residual m))
    (change : Addition.changesPath? (emit src p.writes) name force = some true)
    {s : PathFitting.Slot (emit src p.writes) name} (fits : Addition.FittingSource force s) :
    Effect src (emit src p.writes) name force :=
  from_source oldPath changes read bound room (Addition.path_fitting_from_source change fits).2.1

end ResidualPath
