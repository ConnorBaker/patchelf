import Patchelf.CLI.Flags
import SourceRoleView

open Patchelf Patchelf.Elf Patchelf.CLI ClassView MappedPathSet
namespace PackageRpath.Fitting.Ingress
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

/-- Source roles and resources for the ordinary changed-path mode. One observable linked
    difference suffices to rule out returning the original. -/
structure Original (src text : ByteArray) (e : ElfFile) (s : PathNameSource) (force : Bool)
    (i : Nat) : Prop where
  capture : pathNameSource src = .ok (some s)
  nonempty : text.isEmpty = false
  plain : text.data.contains 0 = false
  changed : (normalize s.meaning).linked[i]? ≠ (setMeaning s.meaning text force).linked[i]?
  covered : src.size ≤ (FileTrailer.ownership src e).stop
  unnamed : e.findIdxByName ResolutionCache.sectionName.toUTF8 = none
  notes : s.view.runtimeCacheNotes src = .ok []
  programs : (pathProgramReads src e).isEmpty = true

private theorem disagree {i : Nat} (a b : PathNameMeaning) (h : a.linked[i]? ≠ b.linked[i]?) :
    (a == b) = false := by
  cases a with | mk sa la wa =>
    cases b with | mk sb lb wb =>
      have different : (la == lb) = false := beq_eq_false_iff_ne.mpr fun eq => h (eq ▸ rfl)
      change (sa == sb && (la == lb && wa == wb)) = false
      simp [different]

attribute [local irreducible] pathNameSource normalize setMeaning checkElected retainChanged
  FileTrailer.ownership PathVersionNeeds.check view View.runtimeCacheNotes
  replaceMultiplePathsBytes validateBytes PathOccurrences.check finish stored shortened chooseSet

theorem Original.identity_refused (a : Original src text e s force i) :
    check src s text force src = .error "requested path or retained symbol/string meaning changed" := by
  have linked : s.linked.isEmpty = false := by
    cases empty : s.linked.isEmpty with
    | false => rfl
    | true =>
      have noRoles := Array.isEmpty_iff.mp empty
      have gap := a.changed
      simp [normalize,setMeaning,requestMeaning,mapStrings,PathNameSource.meaning,noRoles] at gap
  have requested : hasRequestRole s text = true := by simp [hasRequestRole,linked]
  simp [check,requested,checkElected,need,a.capture,disagree _ _ a.changed,
    bind,Except.bind,pure,Except.pure,throw]

theorem Original.cache_free (a : Original src text e s force i) :
    ResolutionCache.cacheOwner src e = .ok none := by
  simpa [ResolutionCache.cacheOwner,FitRights.selectedView a.capture,a.notes,
    bind,Except.bind,pure,Except.pure] using a.unnamed

theorem Original.whole_body (a : Original src text e s force i) :
    (FileTrailer.split src e).body = src := by
  simp only [FileTrailer.split,a.covered,Id.run,↓reduceIte,Bind.bind]
  rfl

/-- The exact residual normal computation after supplying a successful ordinary candidate.
    If the first finish fails, the original chooser handles its existing fallbacks. -/
def afterFit (src text : ByteArray) (s : PathNameSource) (force : Bool) (fit : ByteArray) :
    Option ByteArray := do
  let out ← (match finish src s text force fit with
    | .ok out => some out
    | .error err => (chooseSet src (some s) text force (.error err)).toOption)
  guard ((validateBytes out).isOk)
  (PathOccurrences.check src s text force out).toOption

theorem Original.fitted (a : Original src text e s force i)
    (realized : replaceMultiplePathsBytes {forceRpath := force} src e text = .ok (.bytes fit)) :
    storedMode? src text e force = afterFit src text s force fit := by
  have choice : (chooseSet src (some s) text force (.ok fit)).toOption =
      match finish src s text force fit with
      | .ok out => some out
      | .error err => (chooseSet src (some s) text force (.error err)).toOption := by
    simp only [chooseSet,a.identity_refused,bind,Except.bind,pure,Except.pure]
    cases x : finish src s text force fit <;> rfl
  have guards : ((ResolutionCache.cacheOwner src e).toOption == some none &&
      (s.view.runtimeCacheNotes src).toOption.any List.isEmpty && (pathProgramReads src e).isEmpty) = true := by
    rw [a.cache_free,a.notes,a.programs]; rfl
  have same : ((FileTrailer.split src e).body == src) = true := by rw [a.whole_body]; exact BEq.rfl
  have read : (pathNameSource src).toOption = some (some s) := by rw [a.capture]; rfl
  simp only [storedMode?,a.nonempty,a.plain,Bool.not_false,Bool.true_and,read,a.identity_refused,
    same,guards,guard,ite_true,realized,bind,Except.bind,Except.mapError,Option.bind,pure,Except.pure]
  change (do let out ← (chooseSet src (some s) text force (.ok fit)).toOption
             guard ((validateBytes out).isOk)
             (PathOccurrences.check src s text force out).toOption) = _
  rw [choice]
  rfl

#print axioms Original.fitted
end PackageRpath.Fitting.Ingress
