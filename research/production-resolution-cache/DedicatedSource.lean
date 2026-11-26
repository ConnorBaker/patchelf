import DedicatedResources
import ResidualPath

namespace DedicatedSource
open Editor Editor.Header Editor.ResolutionNote ResidualFile OccurrenceErase
open private fromE start acquire from DedicatedResources

structure Certificate (src : ByteArray) where
  meaning : Meaning
  plan : Plan
  read : interpret src = some meaning
  bound : bind? src meaning = some plan
  sufficient : plan.capacity src (residual meaning)

def Certificate.out (c : Certificate src) := emit src c.plan.writes

theorem Certificate.selected (c : Certificate src) : erase? src = some c.out :=
  (ResidualFile.from_source c.read c.bound c.sufficient).1

theorem Certificate.notes (c : Certificate src) : remaining src = some (state c.out) := by
  simp only [remaining,c.read,Option.map_some]
  exact congrArg some (ResidualFile.from_source c.read c.bound c.sufficient).2.1.symm

/-- Only original names, records, byte permissions and proposed directory writes
    are examined. The prospective note query is never evaluated here. -/
def certify? (src : ByteArray) : Option (Certificate src) := do
  let ⟨m,read⟩ ← (interpret src).attach
  let ⟨p,bound⟩ ← (bind? src m).attach
  let s ← acquire src m false
  let t ← acquire src m true
  let ⟨labels,ls⟩ ← fromE (Section.stringTable (start src) s.rows)
  if h : p.room src ∧ s.scheduled p ∧ t.scheduled p ∧ OriginalInputs src p m s t labels then
    return ⟨m,p,read,bound,from_original h.1 s t h.2.1 h.2.2.1 ls h.2.2.2⟩
  else none

end DedicatedSource
