import Guard
open Patchelf.Elf Patchelf.CLI ClassView StoredNeeded NeededReplacement
namespace CacheTerminal.Shared
open CacheTerminal
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
private theorem readBack (cls : src[4]? = some 1) (endian : src[5]? = some 1)
    (source : view src = .ok v) (pages : (v.i386Pages src).isSome = true)
    (names : providerRows src v = .ok before)
    (holds : ∀ check, providerCheck? src ps = some check → check out = .ok ()) :
    (view out >>= providerRows out) = .ok (before.map (renameProviderRefs ps)) := by
  let check := fun (b : ByteArray) => do
    let after ← if b == src then pure before else providerRows b (← view b)
    need (after == before.map (renameProviderRefs ps)) "replacement changes retained dynamic strings"
  have registered : providerCheck? src ps = some check := by
    simp [providerCheck?,cls,endian,source,pages,names,check,guard,Except.toOption,Option.bind,pure]
  have h := holds check registered
  change (do
    let after ← if out == src then pure before else providerRows out (← view out)
    need (after == before.map (renameProviderRefs ps)) "replacement changes retained dynamic strings") = .ok () at h
  by_cases same : out = src
  · subst out
    simp only [source,bind,Except.bind,names,Except.ok.injEq]
    apply Classical.byContradiction; intro bad
    simp [need,bad,bind,Except.bind,pure,Except.pure,throw] at h
  · simp only [beq_iff_eq,same,if_false] at h
    cases hv : view out with
    | error e => simp [hv, bind, Except.bind] at h
    | ok v' =>
      cases hr : providerRows out v' with
      | error e => simp [hv,hr,bind,Except.bind] at h
      | ok rows =>
        simp only [bind,Except.bind,hr,Except.ok.injEq]
        apply Classical.byContradiction; intro bad
        simp [hv,hr,need,bad,bind,Except.bind,throw] at h

theorem observed (cls : src[4]? = some 1) (endian : src[5]? = some 1)
    (source : view src = .ok v) (pages : (v.i386Pages src).isSome = true)
    (names : providerRows src v = .ok before)
    (first : checkedProvider src a.replacements page = .ok candidate)
    (winner : cacheRemovalPublication src candidate (replacementAlternative a src) false = .ok out) :
    (view out >>= providerRows out) = .ok (before.map (renameProviderRefs a.replacements)) := by
  exact readBack cls endian source pages names (fun _ e => published e first winner)

theorem provider (cls : src[4]? = some 1) (endian : src[5]? = some 1)
    (source : view src = .ok v) (pages : (v.i386Pages src).isSome = true)
    (names : providerRows src v = .ok before)
    (winner : checkedProvider src ps page = .ok out) :
    (view out >>= providerRows out) = .ok (before.map (renameProviderRefs ps)) := by
  exact readBack cls endian source pages names (fun _ e => preferred e winner)

#print axioms provider
#print axioms observed
end CacheTerminal.Shared
