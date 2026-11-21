import ProviderEffect
import NoEarlier
open Patchelf.Elf ClassView StoredNeeded MappedRequirements NeededReplacement VersionWord.Joint ClassView.NeededRoleRows
namespace ProviderSource
theorem selected (o : Owner src) (e : Evidence src ps o.source before)
    (endian : src[4]? = some 1 ∧ src[5]? = some 1)
    (prior : foreignReplaceWithSpelling src ps page = .error why) :
    checkedProvider src ps page = .ok (emit src e.ws) := by
  have old := e.oldRead
  simp only [o.header,bind,Except.bind] at old
  unfold checkedProvider
  simp only [endian.1,endian.2,bne,beq_self_eq_true,Bool.not_true,Bool.false_or,Bool.false_eq_true,if_false,
    o.header,o.pages,Option.isSome_some,Bool.not_true,old,prior,bind,Except.bind]
  exact show Except.mapError (fun _ => why) (providerPathSpelling src none ps (fun out => rawCheck src out before ps)) = _ by rw [e.alt]; rfl
end ProviderSource
