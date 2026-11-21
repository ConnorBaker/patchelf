import ModeCapture
import ModeObjectMeta
import ModeObjectValues
open Patchelf.Elf ClassView StoredNeeded
namespace ModeObjects
private def original (x : Except String α) : Except String {a // x=.ok a} :=
  match x with
  | .ok a => .ok ⟨a,rfl⟩
  | .error e => .error e

def retained (s : ModeWitness.Source src text tag) (cap : ModeVirtual.Capture s) :
    Except String (PLift (∃ vals, mipsPathObjects src=.ok vals ∧ mipsPathObjects (emit src s.ws)=.ok vals)) := do
  let ⟨os,before⟩ ← original (objectLocations s.v src)
  let same ← locations cap.headerSource s.seen
  let proof := fun i : Fin cap.worlds.length => (values src s.ws s.v cap.worlds[i].2.1 os).toOption
  if good : ∀ i, (proof i).isSome then
    let ⟨vals,read⟩ ← original (mipsPathObjects src)
    return ⟨⟨vals,read,by
      rw [←read]
      unfold mipsPathObjects View.worldValues
      simp only [cap.freshView,s.seen,bind,Except.bind,same.down,before,cap.original,cap.freshWorlds]
      apply mapM_eq
      intro w hw
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp hw
      have frame := ((proof i).get (good i)).down
      change cap.worlds[i]=w at hi
      rw [hi] at frame
      simp only [frame]⟩⟩
  throw "MIPS original object lacks file or page support"
end ModeObjects
#print axioms ModeObjects.retained
