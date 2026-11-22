import FormerFile
import Inclusion

open Patchelf Elf CLI ClassView StoredNeeded NeededReplacement EnrolledFile PrivateSpellingPublication
namespace SharedFirstNul
attribute [local irreducible] SourceRequest.qualify FormerSourceRequest.qualify request parse
  ResolutionCache.cacheOwner commandSectionNames NeededSpellingProof.fromOriginal SpellingRoles.qualify
  SpellingRoles.insist validateBytes linuxMips32


/-- Every former original-file certificate returns its original effect, including
    its emitted file, all re-elected observations and the actual publication action. -/
theorem file (src : ByteArray) (pairs : List Names) (ids : List ObjectId) (dest : String) :
    Extends (formerFile src pairs ids dest) (PrivateSpellingPublication.fromOriginal src pairs ids dest) := by
  unfold formerFile PrivateSpellingPublication.fromOriginal
  apply bind_more (same _)
  intro present
  apply bind_more (same _)
  intro enrolled
  apply bind_more (same _)
  intro pp
  apply bind_more (same _)
  intro nn
  apply bind_more (same _)
  intro ty
  apply bind_more (same _)
  intro arch
  apply bind_more (same _)
  intro ⟨cached,owned⟩
  cases cached with
  | some _ => exact same _
  | none =>
    apply bind_more (same _)
    intro ⟨r,requested⟩
    cases r with
    | none => exact same _
    | some r =>
      apply bind_more (same _)
      intro q
      apply bind_more (qualification src (q.offer.writes q.index) r)
      intro checked
      exact same _

end SharedFirstNul
