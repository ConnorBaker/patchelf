import CheckedCache

namespace Patchelf.Research.NeededPublic
open Elf CLI StoredNeeded

private def fact (p : Prop) [Decidable p] (why : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error why

private def parseStage (src : ByteArray) : Except String {pe // parse src = .ok pe} := do
  let ⟨pe,h⟩ ← marked ((parse src).mapError reprStr)
  return ⟨pe,by cases he : parse src <;> simp_all [Except.mapError]⟩

local instance : DecidableEq Auxiliary :=
  inferInstanceAs (DecidableEq (Nat × Nat × Nat × Names))
local instance : DecidableEq VersionRequirements :=
  inferInstanceAs (DecidableEq (List (Nat × List Auxiliary)))

/-- Interpret the real cache result as a fresh substitution source. No stage
    parses or validates the final replacement bytes to construct the witness. -/
def checkStages (src old new : ByteArray) : Except String (CheckedCache src old new) := do
  let ⟨pe,file⟩ ← fileFacts src
  let ⟨candidate,elected⟩ ← marked (ResolutionCache.removalIndex src pe.elf)
  let ⟨i,selected⟩ ← stored candidate
  let ⟨positive⟩ ← fact (0 < i) "section zero is retained"
  let ⟨r?,hr⟩ ← marked (NeededReplacement.request src pe.elf [(old,new)])
  let ⟨r,hr'⟩ ← stored r?
  let ⟨scrub⟩ ← fact (r.invalidate = true) "request keeps the cache"
  let ⟨(mid,ix),drop⟩ ← marked (ResolutionCache.removeWithProgramMap src pe.elf)
  let ⟨mp,mpRead⟩ ← parseStage mid
  let p ← fromSource mid [(old,new)]
  let ⟨active⟩ ← fact (mp.elf.phdrs.any (·.type == Layout.PhType.PT_DYNAMIC) = true) "intermediate runtime table"
  let ⟨changed⟩ ← fact ((p.owners.map (action [(old,new)]) == p.owners) = false) "unchanged request"
  let ⟨obs,hobs⟩ ← marked (interpret src)
  let ⟨same⟩ ← fact (obs = (p.owners,p.versions)) "cache altered names or requirements"
  let ⟨h,ready⟩ ← NeededValidation.qualify mid p.words
  return ⟨pe,file,i,elected.trans (congrArg Except.ok selected),positive,mid,ix,drop,mp,mpRead,
    p,active,changed,r,hr.trans (congrArg Except.ok hr'),scrub,
    hobs.trans (congrArg Except.ok same),h,ready⟩

def certifiedStages (src x y : ByteArray) : Except String
    {out // (∃ owners versions, interpret src = .ok (owners,versions) ∧
      interpret out = .ok (owners.map (action [(x,y)]),versions)) ∧
      ∀ old new dest i m w, operandBytes old 2 true i = .ok x m →
        operandBytes new 3 true m = .ok y w → dest.startsWith "@" = false →
        dest ≠ "" → Reached src w → main (argv old new dest) i = command dest out w} := do
  let c ← checkStages src x y
  return ⟨emit c.mid c.plan.words,by
    obtain ⟨_,_,_,meaning⟩ := c.plan.replacement c.mp.elf c.active c.changed none
    exact ⟨⟨_,_,c.retained,meaning⟩,c.process⟩⟩

end Patchelf.Research.NeededPublic
