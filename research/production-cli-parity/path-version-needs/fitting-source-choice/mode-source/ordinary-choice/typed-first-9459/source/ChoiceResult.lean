import TypedFirst
open Patchelf Patchelf.Elf Patchelf.Elf.StoredNeeded Patchelf.CLI
open Patchelf.Elf.ClassView Patchelf.Elf.ClassView.MappedPathSet
namespace OriginalComparison.ForceCLI
set_option maxHeartbeats 800000
attribute [local irreducible] check validateBytes pathNameSource ResolutionCache.cacheOwner pathProgramReads
theorem FileSource.notFixed (f : FileSource src text dest force) :
    (MappedPathSet.check src f.roles text force src).isOk = false := by
  cases h : MappedPathSet.check src f.roles text force src with
  | error => rfl
  | ok b =>
    obtain ⟨_,t,read,mean,_,_⟩ := check_observed h
    rw [f.see] at read
    cases read
    simp [f.mismatch] at mean

def directSource (src text : ByteArray) (e : ElfFile) (r : PathNameSource) : Bool :=
  (!text.isEmpty && !text.data.contains 0) &&
    ((ResolutionCache.cacheOwner src e).toOption == some none &&
      (r.view.runtimeCacheNotes src).toOption.any List.isEmpty && (pathProgramReads src e).isEmpty)

private theorem okOpt (a : α) : (Except.ok a : Except ε α).toOption = some a := rfl
private theorem errOpt (e : ε) : (Except.error e : Except ε α).toOption = none := rfl
theorem FileSource.direct (f : FileSource src text dest force) :
    storedMode? src text f.pe.elf force =
      if directSource src text f.pe.elf f.roles then some (emit src f.plan.words) else none := by
  have next := first_result f f.notFixed
  have valid : validateBytes (emit src f.plan.words) = .ok () := by
    simp [validateBytes,f.validation.result,f.validation.validation]
  have used := (f.ready.facts f.see f.check).2.2
  cases hi : MappedPathSet.check src f.roles text force src with
  | ok b =>
    have hh := f.notFixed
    rw [hi] at hh
    exact False.elim (Bool.noConfusion (show true = false from hh))
  | error =>
    unfold storedMode? directSource
    by_cases plain : (!text.isEmpty && !text.data.contains 0) = true
    · by_cases resources : ((ResolutionCache.cacheOwner src f.pe.elf).toOption == some none &&
        (f.roles.view.runtimeCacheNotes src).toOption.any List.isEmpty && (pathProgramReads src f.pe.elf).isEmpty) = true
      · simp only [plain, f.see, okOpt, hi, Bool.true_and, resources, guard, ite_true, pure, bind, Option.bind]
        change (do let out ← (chooseSet src (some f.roles) text force (designated src text f.pe.elf force)).toOption
                   guard ((validateBytes out).isOk)
                   (PathOccurrences.check src f.roles text force out).toOption) = _
        rw [next]
        simp only [valid,used,guard,bind,Option.bind,okOpt]; rfl
      · simp only [plain,f.see,okOpt,hi,Bool.true_and,guard,ite_true,if_neg resources,pure,bind,Option.bind]
    · rw [Bool.eq_false_iff.mpr plain]; rfl
end OriginalComparison.ForceCLI
#print axioms OriginalComparison.ForceCLI.FileSource.direct
