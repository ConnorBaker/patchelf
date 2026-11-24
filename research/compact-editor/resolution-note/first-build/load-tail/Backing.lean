import Frame
open Editor Header
namespace TailRead

/-- A body written inside the old file, with only disjoint assignments thereafter. -/
theorem installed (src body : ByteArray) (pos : Nat) (later : Writes)
    (room : pos+body.size ≤ src.size)
    (clear : ∀ w ∈ later, pos+body.size ≤ w.1 ∨ w.1+w.2.size ≤ pos) :
    (Area.mk pos body.size).bytes (emit src ((pos,body)::later)) = body := by
  let a : Area := ⟨pos,body.size⟩
  let mid := body.copySlice 0 src pos body.size
  obtain ⟨pre,old,post,base,width,_,out⟩ := splitWrite src body pos room
  have win : a.bytes mid = body := by
    change (body.copySlice 0 src pos body.size).extract pos (pos+body.size) = body
    rw [←out,←base,ByteArray.extract_append,ByteArray.extract_append_eq_right rfl rfl]
    simp
  have permission : preserves mid [a] later = true := by
    apply List.all_eq_true.mpr
    intro w hw
    rcases clear w hw with later|earlier <;> simp [a,Area.stop,Std.Rco.HasRcoIntersection.intersection] <;> omega
  apply Eq.trans (OldStorage.emit_keeps mid later [a] a permission (by simp) ?_) win
  change pos+body.size ≤ mid.size
  simp [mid,ByteArray.copySlice_eq_append,ByteArray.size_extract]; omega
end TailRead
