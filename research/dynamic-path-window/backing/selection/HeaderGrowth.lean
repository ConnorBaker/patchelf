import NameOnlyRuntimeCore

namespace ElfDenotation.HeaderGrowth
open Growth Growth.FormatSpec NameOnly.RuntimeCore ScalarDescriptionProbe

private theorem span_replay (old : ((GrowRead.readSpan (⟨0⟩ : Span width)).run source).value = .ok bytes)
    (grows : source.size ≤ target.size)
    (same : ∀ i, i < width → source.byte i = target.byte i) :
    (GrowRead.readSpan (⟨0⟩ : Span width)).run target =
      (GrowRead.readSpan (⟨0⟩ : Span width)).run source := by
  apply GrowRead.replay _ source target bytes old grows
  intro i member
  by_cases fits : (⟨0⟩ : Span width).Fits source
  · simp only [GrowRead.readSpan, fits, ↓reduceIte] at member
    obtain ⟨j, _, hj⟩ := List.mem_map.mp member
    apply same i
    have := j.isLt
    omega
  · simp [GrowRead.readSpan, fits] at member

private theorem format_replay (old : (readFormat.run source).value = .ok format)
    (grows : source.size ≤ target.size)
    (same : ∀ i, i < 64 → source.byte i = target.byte i) :
    (readFormat.run target).value = .ok format := by
  cases raw : ((GrowRead.readSpan (⟨0⟩ : Span 16)).run source).value with
  | error e => simp [readFormat, raw, Bind.bind, Except.bind] at old
  | ok bytes =>
    have replay := congrArg Outcome.value (span_replay raw grows (fun i hi => same i (by omega)))
    simp only [readFormat, GrowRead.value_bind_def, replay, raw, Bind.bind, Except.bind] at old ⊢
    simp only [GrowRead.value_require] at old ⊢
    split at old <;> simp_all
    split at old <;> simp_all [GrowRead.value_bind_def, GrowRead.value_fail, Bind.bind, Except.bind]
    all_goals split at old <;> simp_all [GrowRead.value_bind_def, GrowRead.value_fail, Bind.bind, Except.bind]

theorem runtimeHeader_growth
    (old : runtimeHeader source = .ok (order,h))
    (grows : source.size ≤ target.size)
    (same : ∀ i, i < 64 → source.byte i = target.byte i) :
    runtimeHeader target = .ok (order,h) := by
  cases fmt : (readFormat.run source).value with
  | error e => simp [runtimeHeader, fmt, Bind.bind, Except.bind] at old
  | ok format =>
    have fmtTarget := format_replay fmt grows same
    by_cases cls : (format.cls == .elf64) = true
    · cases row : ((Schema.readRow format.order (header .elf64) 0).run source).value with
      | error e => simp [runtimeHeader, fmt, readHeader, row, cls, require, Bind.bind, Except.bind, Pure.pure, Except.pure] at old
      | ok values =>
        have rowTarget := congrArg Outcome.value
          ((Schema.readRow format.order (header .elf64) 0).replay source target values row grows (by
            intro i member
            have bound := (Schema.readRow_support format.order (header .elf64) 0 source i member).2
            exact same i (by simpa [rowSize, header, wordBytes] using bound)))
        by_cases profile : headerProfile source.size ((headerValuesEquiv .elf64) values) = true
        · have profileTarget : headerProfile target.size ((headerValuesEquiv .elf64) values) = true := by
            simp only [headerProfile, Bool.and_eq_true, decide_eq_true_eq] at profile ⊢
            exact ⟨profile.1, Nat.le_trans profile.2 grows⟩
          simpa [runtimeHeader, fmtTarget, fmt, readHeader, rowTarget,
            row, cls, require, profile, profileTarget, Bind.bind, Except.bind] using old
        · simp [runtimeHeader, fmt, readHeader, row, cls, require, profile, Bind.bind, Except.bind, Pure.pure, Except.pure] at old
    · simp [runtimeHeader, fmt, require, cls, Bind.bind, Except.bind, Pure.pure, Except.pure] at old
end ElfDenotation.HeaderGrowth
