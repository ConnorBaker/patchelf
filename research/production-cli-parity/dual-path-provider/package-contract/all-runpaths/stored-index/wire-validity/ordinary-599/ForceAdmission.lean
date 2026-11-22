import Patchelf.CLI.Flags
open Patchelf Elf ClassView CLI

namespace ForceAdmission
private theorem mode (h : (movablePath? a opts src).isSome) :
    opts.forceRpath=true ∧ src[4]?=some 2 ∧ src[5]?=some 1 := by
  unfold movablePath? at h
  simp only [guard,Bind.bind,Option.bind] at h
  split at h <;> try contradiction
  rename_i _ _ _ entered
  split at entered <;> try contradiction
  rename_i guards
  simp only [Bool.and_eq_true,beq_iff_eq] at guards
  grind only

/-- At the class-indexed setter's actual admission expression, a movable FORCE request can
only accept a default-valid result. Later restoration and other dispatch branches are separate. -/
theorem classAdmission (h : (movablePath? a opts src).isSome) (stageInterpreter : Option ByteArray)
    (pathInput out requested : ByteArray)
    (accepted : ((src[4]? == some 1 || src[5]? == some 2) ||
      ((((parse pathInput).isOk && (validateBytes out).isOk) ||
        (!opts.forceRpath && stageInterpreter.isNone && storedPathValid pathInput out requested)) &&
        (out == pathInput || (view pathInput >>= (·.runtimeCacheNotes pathInput)).toOption.any List.isEmpty)))) :
    (validateBytes out).isOk := by
  obtain ⟨force,wide,little⟩ := mode h
  simp [force,wide,little,Bool.and_eq_true] at accepted
  exact accepted.1.2

end ForceAdmission
#print axioms ForceAdmission.classAdmission
