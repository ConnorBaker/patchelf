import Patchelf.Elf.NeededReplacement
open Patchelf.Elf ClassView StoredNeeded NeededReplacement
namespace JointIndex
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

/-- Original resource sufficiency at the actual storing/allocating replacement callback. -/
theorem registered (r : Request) {versions : VersionRequirements} (runtime : r.hasRuntime = true)
    (seen : interpret src = .ok (owners,versions))
    (wanted : r.wanted = (owners.map (action r.options),versions))
    (h : Useful src r.options frame) (e : ElfFile) (page : Option Nat) (reuse : Bool) :
    ∃ out, r.apply src e page reuse frame = .ok out ∧ interpret out = .ok r.wanted ∧
      ∀ s ∈ frame, s.bytes out = s.bytes src := by
  obtain ⟨c,run⟩ := framed_useful h
  obtain ⟨old,aux,before,after⟩ := c.property.1.2
  rw [seen] at before
  cases before
  rw [← wanted] at after
  have intact : frameIntact src c.val frame = true := by
    apply List.all_eq_true.mpr
    intro s hs
    obtain ⟨_,_,_,_,_,_,_,lic⟩ := h
    have inside := (lic.2 s (List.mem_append_left _ hs)).1
    simp [Span.within,inside,c.property.2.2,c.property.2.1 s hs]
  exact ⟨c.val,by simp [Request.apply,runtime,run,Request.check,checkObservation,after,
    intact,Bind.bind,Except.bind,pure,Except.pure],after,c.property.2.1⟩

end JointIndex
