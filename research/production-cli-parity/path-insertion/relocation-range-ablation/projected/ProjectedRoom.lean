import ProjectedBacking
import RelocationResources

namespace Patchelf.Research.SourceStage
open Elf ClassView ClassWrites ProductionInsertion

/-- On this layout family a role retains its file span. Both elections use the
    production backing operation on the source or its planned program fields. -/
def projectedRoom (v : View) (src : ByteArray) (p : PathPlacement) (payload : ByteArray)
    (key : Nat × Nat) : Prop :=
  match v.backing src key.1 key.2, v.backingWith src.size (loadFields v src p) key.1 key.2 with
  | .ok q,.ok r => q.pos = r.pos ∧ q.len = r.len ∧ RelocationClear v p payload q
  | _,_ => False

instance : Decidable (projectedRoom v src p payload key) := by
  unfold projectedRoom
  split <;> infer_instance

variable {v : View} {src mid : ByteArray} {p : PathPlacement}
    {pool dyn ns : ClassView.Section} {s : ByteArray} {force : Bool} {old : Array (Nat × Nat)}
    {refs : Array (Nat × ByteArray)} {di po dynOwner : Fin v.segments.size}

theorem Materials.projected_records (m : Materials v src p pool dyn ns s force old refs di po dynOwner)
    (stage : originalStage v src p pool (insertedPool src pool s) = .ok mid)
    (key : Nat × Nat) (room : projectedRoom v src p (insertedPool src pool s) key) :
    let out := copyPool (insertedPool src pool s) mid p.off
    (v.backing src key.1 key.2).map (·.bytes src) =
      ((stagedView v src p).backing out key.1 key.2).map (·.bytes out) := by
  dsimp only
  rw [m.projected_backing stage]
  unfold projectedRoom at room
  split at room
  next q r start finish =>
    obtain ⟨pos,len,clear⟩ := room
    have eq : q = r := by cases q; cases r; simp_all
    cases eq
    have fit : p.off+(insertedPool src pool s).size ≤ src.size := m.payloadSize ▸ m.copyFits
    rw [start,finish]
    exact congrArg Except.ok (original_span v src mid p pool _ q m.free m.fits fit stage clear).symm
  next => exact room.elim

theorem Materials.room_implies_projected (m : Materials v src p pool dyn ns s force old refs di po dynOwner)
    (key : Nat × Nat) (room : rangeRoom v src p (insertedPool src pool s) key) :
    projectedRoom v src p (insertedPool src pool s) key := by
  obtain ⟨_,stage,_⟩ := original_effect v src p pool (insertedPool src pool s) m.free m.fits
  unfold rangeRoom at room
  split at room
  next q start =>
    obtain ⟨size,old⟩ := room
    obtain ⟨owner,geom⟩ := old.placed
    have target := m.range_backing stage key.1 q owner geom
    rw [m.projected_backing stage,size] at target
    simp only [projectedRoom,start,target,true_and]
    exact old.clear
  next => exact room.elim

end Patchelf.Research.SourceStage
