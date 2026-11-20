import SelectedSections
import SelectedRole
namespace Patchelf.Research.StoredObservation
open Elf Elf.ClassView StoredNeeded RuntimePathStop NameWalk

abbrev Agreement {α : Type} (L R : Rs → PathStrings → α) (a b : PathNameSource) :=
  a.symbols = b.symbols ∧ RoleWalk.linkView L a.linked = RoleWalk.linkView R b.linked ∧
    RoleWalk.worldView L a.worlds = RoleWalk.worldView R b.worlds

/-- Project every role on the original sources and planned writes before constructing the file. -/
def qualify {α : Type} [DecidableEq α] (L R : Rs → PathStrings → α)
    (src : ByteArray) (words : Words) (count : Nat)
    (countSource : (v : View) → CountsFrame v src words) :
    Except String (PLift (∃ a b, pathNameSource src = .ok (some a) ∧
      pathNameSource (emit src words) = .ok (some b) ∧ Agreement L R a b ∧
      retainRuntimeRelocations src (emit src words) = .ok ())) := do
  let ⟨v,h⟩ ← marked (view src)
  let ⟨seen⟩ ← PathPublication.qualifyObserved v src words h (some count)
  let fixed ← fixedPair v src words h seen.2.2
  let ⟨sec⟩ ← qualifySectionsText L R count v src words
  let ⟨roles⟩ ← collect (fun (w : World) => collect (fun o =>
    rolePairText L R count v src words (countSource v) w.2.1 o) w.2.2) fixed.worlds
  return ⟨by
    obtain ⟨_,_,left,right,a,b,rfl,rfl,syms,links,worlds⟩ :=
      RoleWalk.reads_of_steps L R fixed.source fixed.output sec.toSectionsKeep sec.text roles
    exact ⟨a,b,left,right,⟨syms,links,worlds⟩,seen.1⟩⟩

end Patchelf.Research.StoredObservation
#print axioms Patchelf.Research.StoredObservation.qualify
