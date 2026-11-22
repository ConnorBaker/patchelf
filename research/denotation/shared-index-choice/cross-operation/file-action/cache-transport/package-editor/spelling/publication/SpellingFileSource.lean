import SpellingFile
import SourceRequest
import SpellingRoleEffect

open Patchelf Elf CLI ClassView StoredNeeded NeededReplacement EnrolledFile
namespace PrivateSpellingPublication

structure Effect (src : ByteArray) (pairs : List Names) (ids : List ObjectId) (dest : String) where
  out : ByteArray
  valid : validateBytes out = .ok ()
  dependencies : ∃ pe r, parse src = .ok pe ∧ request src pe.elf pairs = .ok (some r) ∧ r.check out = .ok ()
  roles : ∃ s, pathNameSource src = .ok (some s) ∧ pathNameRoles out = .ok (some (NeededSpelling.wanted pairs s.meaning))
  objects : ∃ old, packageObjectReads src ids = .ok old ∧ old.reopen src out ids = .ok old
  cache : ∃ support, (noRuntimeCache out.size).run out = .ok ((),support)
  file : ∀ files opts path w z, IO.FS.readBinFile path w = .ok src z →
    flagFile (args pairs dest files) opts path [] ids w = commitPrepared (args pairs dest files) opts path src (out,none) z

/-- Derive the registered file operation from the two original string tables, retained readers,
    declared file bounds and actual original command inputs. -/
def fromOriginal (src : ByteArray) (pairs : List Names) (ids : List ObjectId) (dest : String) :
    Except String (Effect src pairs ids dest) := do
  let ⟨pairsPresent⟩ ← SpellingRoles.insist (pairs.isEmpty = false) "no replacement"
  let ⟨enrolled⟩ ← SpellingRoles.insist (ids.isEmpty = false) "no subscribed object"
  let ⟨pe,parsed⟩ ← marked ((parse src).mapError parseErrorMessage)
  have opened : parse src = .ok pe := by cases h : parse src <;> simp_all [Except.mapError]
  let ⟨(),names⟩ ← marked (commandSectionNames pe.elf)
  let ⟨ty⟩ ← SpellingRoles.insist ((pe.elf.header.objType != 2 && pe.elf.header.objType != 3) = false) "unsupported object type"
  let ⟨arch⟩ ← SpellingRoles.insist (linuxMips32 src = false) "foreign path publication"
  let ⟨none,free⟩ ← marked (ResolutionCache.cacheOwner src pe.elf) | throw "cached original"
  let ⟨some r,requested⟩ ← marked (request src pe.elf pairs) | throw "unchanged request"
  let q ← NeededSpellingProof.fromOriginal src r.options ids
  let ws := q.offer.writes q.index
  let ⟨checked⟩ ← SourceRequest.qualify src ws r
  let ⟨s,elected,roles⟩ ← SpellingRoles.qualify src ws pairs
  let ⟨same⟩ ← SpellingRoles.insist (NeededSpelling.wanted pairs s.meaning = q.offer.meaning) "different original role request"
  return ⟨emit src ws,q.wire.validated,⟨pe,r,opened,requested,checked⟩,⟨s,elected,roles⟩,
    ⟨q.before,q.originalObjects,q.freshObjects⟩,q.freshCache,fun files opts path =>
      file src r ids pairs dest files opts path q pe pairsPresent enrolled opened names ty requested free arch checked (same ▸ roles)⟩

end PrivateSpellingPublication
