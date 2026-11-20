import VersionPairs
import Certify
open Patchelf.Elf ClassView StoredNeeded PathVersionNeeds
namespace FixedOrigin.Version
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
theorem accepted (d : CacheVersions.Readings src dst s t) :
    checkAfter src s dst t [] {} = .ok () := by
  have ver : check src s dst t = .ok () := by
    unfold check
    split
    · rfl
    · simp [compareReadings,d.before,d.after,d.beforeImports,d.afterImports,need,pure,Except.pure,bind,Except.bind]
  simp [checkAfter,bind,Except.bind,pure,Except.pure,ver]

#print axioms accepted
end FixedOrigin.Version
