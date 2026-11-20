import Patchelf.Elf.MappedRequirements
structure CandidateRequest (α : Type) where
  provider : α
  names : Patchelf.Elf.StoredNeeded.Names
  hash : Nat
  hidden : Bool
  deriving Functor, LawfulFunctor
