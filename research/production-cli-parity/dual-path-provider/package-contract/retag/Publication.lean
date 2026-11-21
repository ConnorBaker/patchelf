import Qualify
import Joined

namespace RetagPackage
open Patchelf.Elf ClassView

/-- Apply directly to validatedOriginal's exact realization and full postcondition.
    The resulting public observation hides the particular splice. -/
theorem Rights.publish (r : Rights src (writes pos) refs) (c : Context Dir Obj) (ordinal : Nat)
    {post : ByteArray → Prop}
    (original : ∃ out, out = Encoder.splice src pos (Writer.writeU64 15) ∧ post out) :
    ∃ out, post out ∧ linkedRead out = .ok refs ∧ read out = .ok refs ∧
      (read out).map (c.provider ordinal) = .ok (c.provider ordinal refs) := by
  obtain ⟨out,eq,done⟩ := original
  obtain ⟨fit,_,_⟩ := r.license.1 (⟨pos,8⟩,Writer.writeU64 15) (by simp [writes])
  rw [← emitted fit] at eq
  subst out
  exact ⟨_,done,r.linked,r.fresh,by simp [r.fresh,Except.map]⟩

#print axioms Rights.publish
end RetagPackage
