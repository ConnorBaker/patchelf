import BackingPlan
import HeaderUpdateReadback

namespace ElfDenotation.IsolatedLoad
open Growth ScalarDescriptionProbe

/-- Source list bounds and separation certify actual construction and every
listed scalar offset update. No emitted-buffer premise is required. -/
theorem makePlacement_readback (original edited : Buffer) (old width sink budget : Nat)
    (fields : List (Nat × Nat)) (hs : old+width ≤ edited.size)
    (hp : original.size ≤ sink) (hb : sink+width ≤ budget)
    (hu : GoodOffsets original.size fields)
    (apart : fields.Pairwise (fun a b => a.1+8 ≤ b.1 ∨ b.1+8 ≤ a.1)) :
    ∃ p, makePlacement original edited old width sink budget fields = .ok p ∧
      ∀ x ∈ fields,
        (((GrowRead.readSpan (⟨x.1⟩ : Span 8)).run (emit order p)).value.map
          (scalar64 order)) = .ok (UInt64.ofNat x.2) := by
  let updates := fields.attach.map fun x =>
    (⟨x.val.1,(hu x.val x.property).1,UInt64.ofNat x.val.2⟩ : OffsetUpdate original.size)
  let p : Placement original edited budget := ⟨old,width,sink,hs,hp,hb,updates⟩
  refine ⟨p,by simp [makePlacement,hs,hp,hb,hu,p,updates,Pure.pure,Except.pure],?_⟩
  have lifted : fields.attach.Pairwise (fun a b =>
      a.val.1+8 ≤ b.val.1 ∨ b.val.1+8 ≤ a.val.1) := by
    have h := apart
    rw [← List.attach_map_subtype_val fields, List.pairwise_map] at h
    exact h
  have disjoint : p.updates.Pairwise (fun a b =>
      a.atByte+8 ≤ b.atByte ∨ b.atByte+8 ≤ a.atByte) := by
    simpa only [p, updates, List.pairwise_map] using lifted
  intro x member
  let selected : OffsetUpdate original.size := ⟨x.1,(hu x member).1,UInt64.ofNat x.2⟩
  have selectedMem : selected ∈ p.updates :=
    List.mem_map.mpr ⟨⟨x,member⟩,List.mem_attach _ _,rfl⟩
  exact selected_offset_read p selected selectedMem disjoint

end ElfDenotation.IsolatedLoad
