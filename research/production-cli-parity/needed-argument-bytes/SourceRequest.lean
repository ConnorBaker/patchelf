import Patchelf.Elf.NeededReplacement

namespace Patchelf.Elf.NeededReplacement

/-- An input with compatible stored codes yields the actual byte-valued request and
    its successful checked edit, including any encoding of nonzero ELF name bytes. -/
theorem byte_request_stored (e : ElfFile)
    (runtime : e.phdrs.any (·.type == Layout.PhType.PT_DYNAMIC) = true)
    (seen : StoredNeeded.interpret src = .ok (owners,versions))
    (changed : (owners.map (StoredNeeded.action pairs) == owners) = false)
    (admitted : StoredNeeded.Useful src pairs) (page : Option Nat) (reuse : Bool) :
    ∃ r out, request src e pairs = .ok (some r) ∧
      r.apply src e page reuse = .ok out ∧
      StoredNeeded.interpret out = .ok (owners.map (StoredNeeded.action pairs),versions) := by
  have source : ∃ r, request src e pairs = .ok (some r) ∧ r.options = pairs ∧
      r.hasRuntime = true ∧ r.wanted = (owners.map (StoredNeeded.action pairs),versions) := by
    simp only [request,runtime,if_true,seen,Bind.bind,Except.bind,changed,Bool.false_eq_true,if_false,
      Pure.pure,Except.pure]
    exact ⟨_,rfl,rfl,rfl,rfl⟩
  obtain ⟨r,computed,options,rt,wanted⟩ := source
  obtain ⟨out,run,meaning⟩ := r.stored_success rt seen (options ▸ wanted) (options ▸ admitted) e page reuse
  exact ⟨r,out,computed,run,meaning.trans (congrArg Except.ok wanted)⟩

end Patchelf.Elf.NeededReplacement

#print axioms Patchelf.Elf.NeededReplacement.byte_request_stored
