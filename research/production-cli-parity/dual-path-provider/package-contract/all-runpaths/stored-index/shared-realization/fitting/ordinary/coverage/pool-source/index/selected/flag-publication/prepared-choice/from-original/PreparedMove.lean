import SuccessfulMove
import SourcePreparation
import Chosen

open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded I386Image CLI
open PackageRpath.Publication
namespace Moved.Publication

def Planned (src raw : ByteArray) := {r : Requested.Result src raw //
  ∃ pe, parse src = .ok pe ∧ Requested.validation r.move.clean = .ok r.move.clean ∧
    ∀ (dest : String) (files : Array String) (opts : Options) (path : System.FilePath),
      opts.forceRpath=true →
      movedPublication? (forceArgs raw dest files) opts path src pe.elf raw =
        some (.ok (do writeOutput (opts.outputPath.getD path) r.move.clean; warnKeptSymbol src r.move.clean))}

private theorem valid (r : Requested.Result src raw)
    (selected : ∃ pe, parse src=.ok pe ∧ moveOrdinaryPool src pe.elf raw r.move.policy = .ok r.move.clean) :
    Requested.validation r.move.clean = .ok r.move.clean := by
  obtain ⟨p,h,call⟩ := r.command
  obtain ⟨q,k,run⟩ := selected
  cases Except.ok.inj (h.symm.trans k)
  exact call.symm.trans run

def planned (src raw : ByteArray) : E (Planned src raw) := do
  match ← Requested.classify src raw false with
  | .accepted r policy =>
    let ⟨done⟩ ← r.finish
    let ⟨ready⟩ ← preparation r
    return ⟨r,by
      obtain ⟨pe,h,run⟩ := done
      exact ⟨pe,h,valid r ⟨pe,h,run⟩,fun d fs o p f =>
        PreparedChoice.firstMove (policy ▸ run) (ready d fs o p f)⟩⟩
  | .rejected _ denied =>
    let ⟨r,policy⟩ ← Requested.fromOriginal src raw true
    let ⟨done⟩ ← r.finish
    let ⟨ready⟩ ← preparation r
    return ⟨r,by
      obtain ⟨pe,h,run⟩ := done
      obtain ⟨other,j,prior⟩ := denied
      cases Except.ok.inj (h.symm.trans j)
      refine ⟨pe,h,valid r ⟨pe,h,run⟩,fun d fs o p f => ?_⟩
      rw [policy] at run
      simp [movedPublication?,ForIn.forIn,prior,run,ready d fs o p f,Id.run,pure,bind]⟩
end Moved.Publication
