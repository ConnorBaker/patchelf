import WithdrawGroups
import CacheProjection
import NoteSelectors
namespace Patchelf.Research.CacheOmit
open Elf Elf.ClassView Elf.StoredNeeded Elf.ResolutionCache
abbrev RowAt (v : View) (b : ByteArray) (origin : Nat) (i : Nat) :=
  v.format.field b v.format.program (origin+i*v.format.program.size)
def rowsMatch (src : ByteArray) (ws : Words) (f : Format) (origin count : Nat)
    (target : Nat → Slot → Nat) (ok : Licensed src ws []) :
    Except String (PLift (∀ i ∈ List.range count,
      f.field (emit src ws) f.program (origin+i*f.program.size) = target i)) := do
  let projected := fun i => Projection.field src ws f f.program (origin+i*f.program.size)
  if matchRows : (List.range count).all fun i => DormantFrame.slots.all fun k =>
      projected i k == target i k then
    return ⟨by
      intro i hi
      funext k
      have hk : k ∈ DormantFrame.slots := by cases k <;> simp [DormantFrame.slots]
      exact (Projection.field_eq ok _ _ _ _).trans <| eq_of_beq <|
        List.all_eq_true.mp (List.all_eq_true.mp matchRows i hi) k hk⟩
  throw "a projected program field differs from the designated row transformation"
theorem worldsGeometry {v u : View} (count : v.segments.size = u.segments.size) (tab : v.pht=u.pht) :
    phtWorlds v p use = phtWorlds u p use := by simp only [phtWorlds,count,tab]
theorem areasGeometry {v u : View} (count : v.segments.size = u.segments.size) :
    noteAreasIn v size p layers = noteAreasIn u size p layers := by simp only [noteAreasIn,count]
end Patchelf.Research.CacheOmit
