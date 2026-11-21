import ProviderEffect
import Success
open Patchelf.Elf ClassView StoredNeeded MappedRequirements NeededReplacement VersionWord.Joint
namespace ProviderSource
theorem originally (o : Owner src) (enrolled : o.source.view.linuxI386 src = true)
    (h : observeRows src = .ok before) :
    originalProviderSet src proposed text ps false true = (match callback src proposed (some text) before ps with
      | .ok () => .ok proposed
      | .error e => (providerPathSpelling src (some text) ps (fun out => callback src out (some text) before ps) true).mapError (fun _ => e)) := by
  simp only [observeRows,o.header,bind,Except.bind] at h
  unfold originalProviderSet
  simp only [o.header,enrolled,h,Bool.false_eq_true,if_false,if_true]
  rfl
theorem failedCallback (h : observeRows proposed = .ok after)
    (wrong : goal (some text) ps before after = false) :
    callback src proposed (some text) before ps = .error "published dynamic strings differ from their role requests" := by
  cases v : view proposed with
  | error e => simp [observeRows,v,bind,Except.bind] at h
  | ok u =>
    simp only [observeRows,v,bind,Except.bind] at h
    change (after.map observePathRole == pathGoal text ps before) = false at wrong
    simp [callback,v,h,wrong,need,bind,Except.bind]
    rfl
theorem corrected (o : Owner src) (enrolled : o.source.view.linuxI386 src = true)
    (e : Evidence src (some text) ps o.source before) (seen : observeRows proposed = .ok after)
    (wrong : goal (some text) ps before after = false) :
    originalProviderSet src proposed text ps false true = .ok (emit src e.ws) := by
  rw [originally o enrolled e.oldRead,failedCallback seen wrong,e.alt]; rfl
end ProviderSource
#print axioms ProviderSource.corrected
