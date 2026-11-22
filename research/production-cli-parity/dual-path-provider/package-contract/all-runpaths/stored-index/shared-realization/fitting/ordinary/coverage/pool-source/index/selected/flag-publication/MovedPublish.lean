import MovingPayload
import OriginalChecked
import OrdinaryPublication
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded I386Image CLI
open PackageRpath.Publication
namespace Moved.Publication

/-- Conditions on the request and original file for the changed, single-path
    publication law; the cleaned file is elected from the assignment model. -/
def write (r : Requested.Result src raw) : E (PLift (∀ (dest : String) (files : Array String)
    (opts : Options) (path : System.FilePath), opts.forceRpath=true →
    publishPathOrNeeded (forceArgs raw dest files) opts path src r.move.clean =
      (do writeOutput (opts.outputPath.getD path) r.move.clean; warnKeptSymbol src r.move.clean))) := do
  let s := r.move.before
  let ⟨p⟩ ← payloads r.move
  let ⟨h⟩ ← demand (src[4]?=some 2 ∧ src[5]?=some 1 ∧ src[18]?=some 183 ∧
      raw.data.contains 0=false ∧ PathOccurrences.multiple s=false ∧
      s.worlds.any (fun world => world.2.any fun x => x.strings.any (fun kv => pathTag kv.1 && kv.2.isNone))=false ∧
      (normalize s.meaning == setMeaning s.meaning raw true)=false) "expected native changed single readable path"
  return ⟨by
    obtain ⟨cls,little,machine,plain,single,readable,diff⟩ := h
    have changed : r.move.clean≠src := by
      intro eq
      have roles := r.seen
      rw [eq,r.move.original] at roles
      have same := r.names.requested
      rw [show r.target=s from (Option.some.inj (Except.ok.inj roles)).symm] at same
      simp [same,s] at diff
    dsimp only [s] at readable
    exact fun dest files opts path force => publish raw src r.move.clean s dest files opts path cls little machine plain single
      r.move.original (by simp only [force,PathOccurrences.evidence,r.move.original,Option.any_some,readable,
        Bool.false_and,Bool.false_eq_true,if_false];rfl) changed (force ▸ r.check) p⟩
end Moved.Publication
