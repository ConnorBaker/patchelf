import CacheModeOutput
import CacheModePublish
import PublicationFacts
import FittingOccurrence
open Patchelf Patchelf.Elf ClassView StoredNeeded Patchelf.CLI MappedPathSet Patchelf.Research.FreshPath
open OriginalComparison.ForceCLI (output warning)
namespace CacheFitImage.TwoMode
theorem FullOutput.phase (debug : Bool) (q : FullOutput force src text pe dest #[file])
    (old : pathNameSource src = .ok (some s)) (ready : OccurrenceReady s text)
    (arch : src[4]?=some 2 ∧ src[5]?=some 1 ∧ src[18]?=some 183)
    (os : ∃ u v, osPathPayloads src = .ok u ∧ osPathPayloads (emit (emit src q.b.x.val) q.a.f.plan.words) = .ok v ∧ (u == v)=true)
    (out : ByteArray) (physical : out = emit (emit src q.b.x.val) q.a.f.plan.words)
    (diff : src ≠ out) (check : MappedPathSet.check src s text force out = .ok out)
    (w w' : Void IO.RealWorld) (rd : IO.FS.readBinFile ⟨file⟩ w = .ok src w') :
    flagFile (args text dest #[file] force) (options dest debug force) ⟨file⟩ w =
      (do output ⟨dest⟩ out; warning src out) w' := by
  subst out
  obtain ⟨z,opened,has,meaning,_,ver,rel,obj⟩ := VersionSupport.Fitting.publication_facts old diff check
  obtain ⟨elect,goal,effect⟩ := ready.facts old check
  have native : (src[4]? == some 1 || src[5]? == some 2) = false := by rw [arch.1,arch.2.1];rfl
  have low := publish text dest #[file] ⟨file⟩ (options dest debug force) src _ s z arch.1 arch.2.1
    arch.2.2 diff ready.plain elect has opened (goal.trans (congrArg Except.ok meaning.symm)) ver obj os rel force
  exact (preferred text dest #[file] _ ⟨file⟩ src _ s native old (q.requested debug) effect w w' rd).trans (congrFun low w')

end CacheFitImage.TwoMode
