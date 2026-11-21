import AssignedBindings
open Patchelf Elf ClassView StoredNeeded
namespace ModeVersions
/-- A window admitted by the raw-byte license always produces the identical
value under the source-assignment reader, including split/zero-fill backing. -/
theorem raw_window (v : View) (src : ByteArray) (ws : Words) (ls : List LoadPages) (a n : Nat)
    {x : {b // v.runtimeBytes (some ls) src a n=.ok b ∧ v.runtimeBytes (some ls) (emit src ws) a n=.ok b}}
    (old : ModeObjects.protectedRead v src ws ls a n=.ok x) :
    ∃ y : {b // v.runtimeBytes (some ls) (emit src ws) a n=.ok b}, mappedAssignment v src ws ls a n=.ok y ∧ y.val=x.val := by
  have success : (mappedAssignment v src ws ls a n).isOk := by
    unfold mappedAssignment
    split
    next area hr =>
      have fits : area.pos+area.len≤src.size := by
        simp only [View.runtimeOrigin] at hr
        split at hr <;> try contradiction
        rename_i off hit
        by_cases h : off+n≤src.size
        · simp [h,need,bind,Except.bind,pure,Except.pure] at hr
          subst area; exact h
        · simp [h,need,bind,Except.bind] at hr
      rw [dif_pos fits]; rfl
    next => rw [old]; cases x with | mk val proof => rcases proof with ⟨_,_⟩; rfl
  cases h : mappedAssignment v src ws ls a n with
  | error e => rw [h] at success; contradiction
  | ok y => exact ⟨y,rfl,Except.ok.inj (y.property.symm.trans x.property.2)⟩

theorem raw_bindings (f : Format) (req : List VersionReference.Requirement) (pairs : List Names)
    (allow : Bool) (t : MappedVersym.Table) :
    checkBindings f req pairs allow t t=.ok ⟨rfl⟩ := by
  simp [checkBindings,pure,Except.pure]
end ModeVersions
#print axioms ModeVersions.raw_window
