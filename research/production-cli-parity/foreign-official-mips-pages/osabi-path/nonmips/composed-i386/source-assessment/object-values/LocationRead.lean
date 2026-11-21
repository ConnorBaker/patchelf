import ObjectReads
import ProjectedDynamic
import Patchelf.CLI.Flags
open Patchelf Elf ClassView StoredNeeded I386Insertion I386Image Fields.Objects
namespace I386Object

def ModelLocations (p : Model) := nominal p.v p.size p.row
def locations (p : Model) (g : p.Frame) :
    Except String (PLift (objectLocations p.v p.out=ModelLocations p)) := do
  let ⟨hh⟩ ← demand (∀ i : Fin p.v.sections.size, p.support p.format.sectionTable (p.v.shBase i))
    "source section scalar outside preserved image"
  let ⟨ss⟩ ← demand (∀ a∈p.v.sections.zipIdx.toList, a.1.kind=2 ∨ a.1.kind=11 →
    ∀ j : Fin (a.1.file.len/p.format.symbol.size), p.support p.format.symbol (a.1.file.pos+j.val*p.format.symbol.size))
    "source symbol scalar outside preserved image"
  return ⟨by
    rw [←actual,placed_size _ _ g.install]
    apply objectLocations_eq false p.v (p.v.format.field p.out) p.row p.size (2^32) false (fun _ _ => false) (fun _ _ => false)
    · intro i h
      have hi : i<p.v.sections.size := by simpa using h
      exact rowAt_eq _ _ g.install (hh ⟨i,hi⟩)
    · intro tab i mem kind j hj
      exact rowAt_eq _ _ g.install (ss (tab,i) (Array.mem_def.mp mem) kind ⟨j,hj⟩)
    · intros;rfl⟩
end I386Object
#print axioms I386Object.locations
