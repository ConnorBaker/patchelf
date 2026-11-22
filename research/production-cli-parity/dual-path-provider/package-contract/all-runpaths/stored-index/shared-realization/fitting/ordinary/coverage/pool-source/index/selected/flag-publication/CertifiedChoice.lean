import SuccessfulMove
import MovedPublish
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded I386Image CLI PackageRpath.Publication
namespace Moved.Publication
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

/-- The same selected consumers, typed validity and normal publication for any realization. -/
def Good (src raw out : ByteArray) : Prop :=
  (∃ s t, pathNameSource src=.ok (some s) ∧ pathNameSource out=.ok (some t) ∧
    normalize t.meaning = setMeaning s.meaning raw true ∧ check src s raw true out=.ok out) ∧
  Requested.validation out=.ok out ∧ ∀ (dest : String) (files : Array String)
    (opts : Options) (path : System.FilePath), opts.forceRpath=true →
    publishPathOrNeeded (forceArgs raw dest files) opts path src out =
      (do writeOutput (opts.outputPath.getD path) out; warnKeptSymbol src out)

/-- Turn any proposed layout into an eligible result before external IO. -/
def certify (src raw out : ByteArray) : E {b // Good src raw b} := do
  let ⟨some s,old⟩ ← getRead (pathNameSource src) | throw "missing original roles"
  let ⟨tested,ok⟩ ← getRead (check src s raw true out)
  let ⟨typed,valid⟩ ← getRead (Requested.validation out)
  let ⟨a,left⟩ ← getRead (osPathPayloads src)
  let ⟨b,right⟩ ← getRead (osPathPayloads out)
  let ⟨resources⟩ ← demand (src[4]?=some 2 ∧ src[5]?=some 1 ∧ src[18]?=some 183 ∧
    raw.data.contains 0=false ∧ PathOccurrences.multiple s=false ∧
    s.worlds.any (fun w => w.2.any fun r => r.strings.any (fun kv => pathTag kv.1 && kv.2.isNone))=false) "native singleton"
  let ⟨bytes⟩ ← demand ((out == src)=false ∧ (tested == out)=true ∧ (typed == out)=true ∧ (a == b)=true) "ineligible changed-file publication"
  return ⟨out,by
    rcases resources with ⟨cls,little,machine,plain,single,names⟩
    rcases bytes with ⟨diff,ht,hv,payload⟩
    have changed := beq_eq_false_iff_ne.mp diff
    rw [beq_iff_eq.mp ht] at ok
    rw [beq_iff_eq.mp hv] at valid
    obtain ⟨t,new,_,_,meaning,_⟩ := projections old changed ok
    exact ⟨⟨s,t,old,new,meaning,ok⟩,valid,fun dest files opts path force =>
      publish raw src _ s dest files opts path cls little machine plain single old
        (by simp only [force,PathOccurrences.evidence,old,Option.any_some,names,Bool.false_and,
              Bool.false_eq_true,if_false];rfl) changed (force ▸ ok) ⟨a,b,left,right,payload⟩⟩⟩

def movedAnswer (src raw : ByteArray) : E {out // Good src raw out} := do
  let ⟨r,success⟩ ← Requested.succeed src raw
  let ⟨publish⟩ ← write r
  return ⟨r.move.clean,by
    obtain ⟨p,h,called⟩ := r.command
    obtain ⟨q,k,moved⟩ := success
    cases Except.ok.inj (h.symm.trans k)
    exact ⟨⟨r.move.before,r.target,r.move.original,r.seen,r.names.requested,r.check⟩,called.symm.trans moved,publish⟩⟩

/-- A pure earlier search with the same result type may succeed or decline.
    The source-qualified mover is evaluated only if it is needed. -/
def choose (early : E {out // Good src raw out}) :=
  early.orElseLazy (fun _ => movedAnswer src raw)

theorem exists_choice (early : E {out // Good src raw out})
    (original : Requested.succeed src raw=.ok r) (resources : write r.val=.ok rights) :
    ∃ answer, choose early=.ok answer ∧ Good src raw answer.val := by
  cases first : early with
  | ok answer => exact ⟨answer,rfl,answer.property⟩
  | error _ =>
    simp only [choose,Except.orElseLazy,movedAnswer,original,resources,bind,Except.bind]
    exact ⟨_,rfl,Subtype.property _⟩
end Moved.Publication
