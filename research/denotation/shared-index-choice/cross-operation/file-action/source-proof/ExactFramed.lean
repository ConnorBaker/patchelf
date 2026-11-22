module
public import Patchelf.Elf.NeededReplacement
import all Patchelf.Elf.StoredNeeded
import all Patchelf.Elf.NeededReplacement

@[expose] public section
open Patchelf.Elf ClassView StoredNeeded NeededReplacement

/-- Identify the physical output of the successful stored branch for subsequent readback. -/
theorem JointIndex.exactFramed (r : Request) (runtime : r.hasRuntime = true)
    (acquired : (requirements src.size).run src = .ok (((f,sites),aux),ss))
    (fields : Aligned (fun s a => Claimed src r.options f s a (frame ++ ss)) sites asgn)
    (lic : Licensed src (writes sites asgn) (frame ++ ss))
    (applied : r.apply src e page reuse frame = .ok out) :
    out = emit src (writes sites asgn) := by
  obtain ⟨c,run⟩ := framed_useful (early := true) ⟨f,sites,aux,ss,asgn,acquired,fields,lic⟩
  have computed : (setFramed src r.options frame).map Subtype.val = .ok (emit src (writes sites asgn)) := by
    simp [setFramed,marked_ok acquired,assign_claim fields,lic,Bind.bind,Except.bind,pure,Except.pure,Except.map]
  rw [run] at computed
  simp only [Request.apply,runtime,if_true,run,Bind.bind,Except.bind,pure,Except.pure] at applied
  cases verified : r.check c.val <;> simp [verified] at applied
  split at applied <;> simp_all
  exact applied.symm.trans (Except.ok.inj computed)
