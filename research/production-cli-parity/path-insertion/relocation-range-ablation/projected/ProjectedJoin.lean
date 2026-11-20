import RuntimeStage
import ProjectedRoom
import RelocationPath
import RelocationRequests

namespace Patchelf.Research.SourceStage
open Elf ClassView ClassWrites ProductionInsertion RelocationReads

private theorem DynamicReads.active {entries : Array (Nat × Nat)} (h : DynamicReads file v i va q entries) : Nonempty (Active file v entries) := by
  obtain ⟨seg, atSeg, len⟩ := h.segment
  exact ⟨⟨i,seg,q,h.parsed,h.elected,atSeg,by rw [len]; exact Nat.ne_of_gt h.nonempty,
    by rw [h.address,len]; exact h.backing,h.rows⟩⟩

/-- Every query comes from the source runtime DYNAMIC. File spans, owner ordinals
    and planned fields belong to this realization and are absent from the result. -/
def projectedRooms (v : View) (src : ByteArray) (p : PathPlacement) (payload : ByteArray) (old : Rows) :=
  ∀ key ∈ requests old, projectedRoom v src p payload key

instance : Decidable (projectedRooms v src p payload old) := by
  unfold projectedRooms
  infer_instance

variable {v : View} {src mid : ByteArray} {p : PathPlacement}
    {pool dyn ns : ClassView.Section} {s : ByteArray} {old : Rows}
    {refs : Array (Nat × ByteArray)} {di po dynOwner : Fin v.segments.size}

/-- The actual runtime reader commutes with insertion on every admitted source.
    Encoding, role, declared width/count and ordered record bytes are all retained. -/
theorem Materials.projectedRelocations
    (m : Materials v src p pool dyn ns s false old refs di po dynOwner)
    (stage : originalStage v src p pool (insertedPool src pool s) = .ok mid)
    (rows : v.format.rows src dyn.file = .ok old)
    (dynamic : v.backing src dyn.addr dyn.file.len = .ok dyn.file)
    (room : projectedRooms v src p (insertedPool src pool s) old) :
    let out := copyPool (insertedPool src pool s) mid p.off
    runtimeRelocations out = runtimeRelocations src := by
  obtain ⟨h, h'⟩ := m.dynamic_stage stage rows dynamic
  obtain ⟨a⟩ := h.active
  obtain ⟨b⟩ := h'.active
  have fmt := (table_shape (p := p) (source_metadata _ _ _ m.geometry m.seen m.bounds)).1
  apply retained a b fmt
  · intro k hk
    have tag : p.tag = 29 := m.tag
    rw [updatedRows,tag]
    apply fields_append old (movePool p.addr p.poolSize) p.oldSize (fun _ => rfl) _ k hk
    rintro ⟨t,x⟩ ht
    have n5 : t ≠ 5 := by rintro rfl; exact (by decide : 5 ∉ fields) ht
    have n10 : t ≠ 10 := by rintro rfl; exact (by decide : 10 ∉ fields) ht
    simp [movePool,n5,n10]
  · intro addr len demand
    exact m.projected_records stage (addr,len) (room (addr,len) ((demand_iff _ _ _).mp demand))

theorem Materials.projectedRelocations_checked
    (m : Materials v src p pool dyn ns s false old refs di po dynOwner)
    (stage : originalStage v src p pool (insertedPool src pool s) = .ok mid)
    (rows : v.format.rows src dyn.file = .ok old)
    (dynamic : v.backing src dyn.addr dyn.file.len = .ok dyn.file)
    (room : projectedRooms v src p (insertedPool src pool s) old)
    (result : Format × Array RelocationTable) (source : runtimeRelocations src = .ok result) :
    retainRuntimeRelocations src (copyPool (insertedPool src pool s) mid p.off) = .ok () :=
  checked _ _ result source (m.projectedRelocations stage rows dynamic room)

end Patchelf.Research.SourceStage
