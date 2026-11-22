import Acquire
import Reached
import FileContext
open Patchelf Elf ClassView StoredNeeded CLI
namespace LicensedFitting
theorem context (r : Fitted src raw extra tag) (opts : Options) (label : String)
    (enrolled : opts.consumers = [FileConsumer.retain label EntryObservation.exitBit]) :
    checkFileContext opts src (emit src r.words) = .ok () := by
  have fresh : EntryObservation.exitBit (emit src r.words) = .ok ((r.operand >>> r.bit) &&& 1) := by
    simp [EntryObservation.exitBit,r.observed,bind,Except.bind,pure,Except.pure]
  have old := r.retained.symm.trans fresh
  unfold checkFileContext
  rw [enrolled,EnrolledBootstrap.all]
  intro c hc
  obtain rfl := List.mem_singleton.mp hc
  exact (EnrolledBootstrap.retain _).mpr ⟨_,old,fresh⟩

/-- The original certificate discharges the producer and executable context.
    The remaining typed/publication guards are intentionally visible. -/
theorem afterGuards (a : FlagArgs) (opts : Options) (r : Fitted src raw extra (if opts.forceRpath then 15 else 29))
    (label : String) (enrolled : opts.consumers = [FileConsumer.retain label EntryObservation.exitBit])
    (pe : ParsedElf) (parsed : parse src = .ok pe) (warning : Option ByteArray)
    (gates : preparePoolPublication a opts src pe.elf (emit src r.words) = .ok (emit src r.words,warning))
    (valid : validateBytes (emit src r.words) = .ok ()) (pathCheck : PathOccurrences.check src r.source raw opts.forceRpath (emit src r.words) = .ok (emit src r.words)) :
    ∃ chosen : AcceptedFile opts src, fittedWithReads a opts src raw extra = .ok chosen ∧ chosen.val = (emit src r.words,warning) := by
  have f := context r opts label enrolled
  refine ⟨⟨_,f⟩,?_,rfl⟩
  simp only [fittedWithReads,r.acquired,bind,Except.bind,r.produces,parsed,Except.mapError, gates,beq_self_eq_true,
    need,if_true,pure,Except.pure,valid,pathCheck]
  exact EnrolledBootstrap.accepted f
end LicensedFitting
#print axioms LicensedFitting.context
#print axioms LicensedFitting.afterGuards
