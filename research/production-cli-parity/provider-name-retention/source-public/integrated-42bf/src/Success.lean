import Shared
open Patchelf.Elf ClassView StoredNeeded MappedRequirements NeededReplacement
namespace ProviderSuccess
theorem fallback {src out : ByteArray} {ps : List Names} {check : ByteArray → Except String Unit}
    (h : providerPathSpelling src none ps check = .ok out) : check out = .ok () := CacheTerminal.pureProvider h

/-- Every accepted dependency edit on an enrolled source reopens the ordered
    partial-name roles. The shortcut for unchanged bytes uses the original read. -/
theorem provider {src out : ByteArray} {ps : List Names} {page : Nat} {v : View} {before}
    (id32 : src[4]? = some 1) (little : src[5]? = some 1) (viewed : view src = .ok v)
    (pages : (v.i386Pages src).isSome = true) (roles : providerRows src v = .ok before)
    (accepted : checkedProvider src ps page = .ok out) :
    (do providerRows out (← view out)) = .ok (before.map (renameProviderRefs ps)) :=
  CacheTerminal.Shared.provider id32 little viewed pages roles accepted
end ProviderSuccess
