import Patchelf.CLI.Flags
open Patchelf.CLI Patchelf.Elf.ClassView
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
deriving instance ReflBEq, LawfulBEq for PathNameMeaning

private theorem need_true {b : Bool} {msg : String}
    (h : (if b then Except.ok () else Except.error msg) = .ok ()) : b = true := by
  cases b <;> simp_all

theorem checked_removal {src out : ByteArray} {source : PathNameSource}
    (sourceRead : pathNameSource src = .ok (some source))
    (checked : checkRemoval src out (some source) = .ok ()) :
    pathNameRoles out = .ok (some source.meaning.withoutPaths) := by
  unfold checkRemoval at checked
  simp only at checked
  split at checked
  · rename_i eq
    have equal : src = out := eq_of_beq eq
    subst out
    have same : source.meaning == source.meaning.withoutPaths := by
      apply need_true (msg := "path removal differs in an elected dynamic role")
      exact checked
    change Option.map PathNameSource.meaning <$> pathNameSource src = _
    rw [sourceRead]
    exact congrArg (fun m => Except.ok (some m)) (eq_of_beq same)
  · cases result : pathNameRoles out with
    | error e => simp [result, Bind.bind, Except.bind] at checked
    | ok target =>
      have same : target == some source.meaning.withoutPaths := by
        apply need_true (msg := "path removal differs in an elected dynamic role")
        rw [result] at checked
        exact checked
      exact congrArg Except.ok (eq_of_beq same)

/-- Genuine absence in the independently acquired roles and in the original
scalar removal reader suffices for this actual candidate choice to be identity. -/
theorem absent_useful {src : ByteArray} {roles : PathNameSource} {r : RuntimePathStop.Read}
    (acquired : pathNameSource src = .ok (some roles))
    (noPaths : roles.meaning = roles.meaning.withoutPaths)
    (original : RuntimePathStop.read src = .ok r)
    (noTags : r.rows.all DynamicRows.retained = true) :
    (do chooseRemoval src (← pathNameSource src) (removeRuntimePaths src)) = .ok src := by
  have preferred : removeRuntimePaths src = .ok src := by
    simp only [removeRuntimePaths, RuntimePathStop.remove, original, Bind.bind, Except.bind,
      noTags, if_true, pure, Except.pure]
  have checked : checkRemoval src src (some roles) = .ok () := by
    have equal : (some roles.meaning == some roles.meaning.withoutPaths) = true :=
      beq_iff_eq.mpr (congrArg some noPaths)
    unfold checkRemoval
    simp only
    split
    · change (if (some roles.meaning == some roles.meaning.withoutPaths) = true
          then Except.ok () else Except.error "path removal differs in an elected dynamic role") = _
      rw [if_pos equal]
    · rename_i ne
      exact (ne BEq.rfl).elim
  simp only [acquired, Bind.bind, Except.bind, chooseRemoval, preferred, checked, pure, Except.pure]
