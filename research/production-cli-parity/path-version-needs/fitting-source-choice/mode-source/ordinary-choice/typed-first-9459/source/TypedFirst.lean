import PreparedFile
import CleanupSource
open Patchelf Patchelf.Elf Patchelf.Elf.StoredNeeded Patchelf.CLI
open Patchelf.Elf.ClassView Patchelf.Elf.ClassView.MappedPathSet
namespace OriginalComparison.ForceCLI
set_option maxHeartbeats 1600000
def designated (src text : ByteArray) (e : ElfFile) (force : Bool) : Except String ByteArray := do
  let .bytes b ← (replaceMultiplePathsBytes {forceRpath := force} src e text).mapError reprStr
    | throw "missing ordinary byte candidate"
  return b

theorem first_result (f : FileSource src text dest force)
    (newRequest : (check src f.roles text force src).isOk = false) :
    chooseSet src (some f.roles) text force (designated src text f.pe.elf force) =
      .ok (emit src f.plan.words) := by
  have action := (fromOriginal f.plan).1
  change replaceMultiplePathsBytes {forceRpath := force} src f.pe.elf text = _ at action
  have offered : designated src text f.pe.elf force = .ok (emit src f.plan.words) := by
    unfold designated
    rw [action]
    rfl
  have clean := Patchelf.Research.Fitting.ordinary_cleanup src (emit src f.plan.words) f.roles f.skip
  cases h : check src f.roles text force src with
  | ok => rw [h] at newRequest; exact False.elim (Bool.noConfusion (show true = false from newRequest))
  | error =>
    simp [chooseSet,h,offered,finish,clean,f.check,bind,Except.bind,pure,Except.pure]
end OriginalComparison.ForceCLI
#print axioms OriginalComparison.ForceCLI.first_result
