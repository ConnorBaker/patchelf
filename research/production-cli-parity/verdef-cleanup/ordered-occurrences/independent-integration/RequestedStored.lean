import Patchelf.Elf.NeededReplacement

namespace Patchelf.Elf.NeededReplacement

/-- An actual change selected from the original runtime and linked observations
    reaches both the production request constructor and its byte-emitting action. -/
theorem requested_stored {src : ByteArray} {e : ElfFile} {pairs : List (String × String)}
    (runtime : e.phdrs.any (·.type == Layout.PhType.PT_DYNAMIC) = true)
    (seen : StoredNeeded.interpret src = .ok (owners, versions))
    (changed : (owners.map (StoredNeeded.action (asBytes pairs)) == owners) = false)
    (available : StoredNeeded.Useful src (asBytes pairs)) (page : Option Nat) (reuse : Bool) :
    ∃ r out, request src e pairs = .ok (some r) ∧ r.apply src e page reuse = .ok out ∧
      StoredNeeded.interpret out = .ok (owners.map (StoredNeeded.action (asBytes pairs)), versions) := by
  generalize h : request src e pairs = v
  unfold request at h
  simp [runtime, seen, changed, Bind.bind, Except.bind, pure, Except.pure] at h
  subst v
  generalize owners.any _ = flag
  let r : Request := ⟨pairs, true, (owners.map (StoredNeeded.action (asBytes pairs)),versions), flag⟩
  obtain ⟨out, run, obs⟩ := Request.stored_success (r := r) rfl seen rfl available e page reuse
  exact ⟨r, out, rfl, run, obs⟩

end Patchelf.Elf.NeededReplacement
