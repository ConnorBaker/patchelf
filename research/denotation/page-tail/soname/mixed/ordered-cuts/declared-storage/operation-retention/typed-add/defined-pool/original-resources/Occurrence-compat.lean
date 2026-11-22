import VerdefNames
open Patchelf Elf ClassView Research.VerdefPath
namespace DefinedPool
theorem retainedNames (seen : definitionNames f bytes count old=.ok names)
    (keep : ∀ x ∈ names, old.lookup x.1=some x.2 → newPool.lookup x.1=some x.2) :
    definitionNames f bytes count newPool=.ok names :=
  definitionNames_of_hits seen (fun x hx => keep x hx (definitionNames_source_hits seen x hx))
end DefinedPool
