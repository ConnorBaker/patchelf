import Acquisition
import Materials
import PriorClients
open Patchelf Elf ClassView CLI
namespace SharedRole
theorem growingMover (b : ByteArray) (e : ElfFile) (raw : ByteArray)
    (place : PathNameSource → Except String ByteArray) (growing force : Bool) :
    moveOrdinaryPoolUsing b e raw place growing force = priorMoveOrdinaryPoolUsing b e raw place growing force := by
  unfold moveOrdinaryPoolUsing priorMoveOrdinaryPoolUsing
  simp only [sameForce] <;> rfl

open NeededReplacement StoredNeeded in
theorem replaceSpelling (b : ByteArray) (pairs : List Names) (s : MappedRequirements.Source)
    (orig : Observation) : originalSpelling b pairs s orig = priorOriginalSpelling b pairs s orig := by
  unfold originalSpelling priorOriginalSpelling
  simp only [sameSpelling] <;> rfl
end SharedRole
