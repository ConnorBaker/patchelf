import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.CLI ClassView StoredNeeded NeededReplacement
namespace CacheTerminal
private theorem pass {m : Except String α} {next : α → Except String β}
    (h : (m >>= next) = .ok y) : ∃ x, m = .ok x ∧ next x = .ok y := by
  cases m <;> simp_all [bind,Except.bind]
theorem alternative (enrolled : providerCheck? src a.replacements = some check)
    (ran : replacementAlternative a src () = .ok out) : check out = .ok () := by
  unfold replacementAlternative at ran
  repeat first | split at ran | (obtain ⟨_,_,ran⟩ := pass ran)
  all_goals simp_all [bind,Except.bind,pure,Except.pure]

theorem pureProvider (ran : providerPathSpelling src none ps check = .ok out) :
    check out = .ok () := by
  unfold providerPathSpelling at ran
  obtain ⟨_,_,ran⟩ := pass ran
  split at ran <;> try contradiction
  obtain ⟨_,_,ran⟩ := pass ran
  obtain ⟨_,_,ran⟩ := pass ran
  split at ran <;> try contradiction
  dsimp only [Option.isSome,Bool.false_and] at ran
  split at ran
  · obtain ⟨_,run,eq⟩ := pass ran
    cases eq
    obtain ⟨_,_,ran⟩ := pass run
    obtain ⟨_,_,ran⟩ := pass ran
    obtain ⟨_,ok,ran⟩ := pass ran
    repeat obtain ⟨_,_,ran⟩ := pass ran
    cases ran
    exact ok
  · contradiction

theorem preferred (enrolled : providerCheck? src ps = some check)
    (ran : checkedProvider src ps page = .ok out) : check out = .ok () := by
  unfold checkedProvider at ran
  simp only [enrolled] at ran
  split at ran
  next r h =>
    cases ran
    obtain ⟨_,_,h⟩ := pass h
    obtain ⟨_,ok,h⟩ := pass h
    cases h
    exact ok
  next msg _ =>
    cases h : providerPathSpelling src none ps check true with
    | error e => simp [h,Except.mapError] at ran
    | ok x =>
      have e : x = out := by simpa [h,Except.mapError] using ran
      exact e ▸ pureProvider h

private theorem winner (ran : cachePublication src first alt = .ok out) :
    out = first ∨ alt () = .ok out := by
  unfold cachePublication at ran
  by_cases gate : ((src[4]? == some 1 || src[5]? == some 2) && src != first) = true
  · simp only [gate,if_true,pure_bind] at ran
    obtain ⟨_,_,ran⟩ := pass ran
    cases h : (noRuntimeCache first.size).run first with
    | ok b => simp only [h,pure,Except.pure,Except.ok.injEq] at ran; exact Or.inl ran.symm
    | error e =>
      cases a : alt () with
      | error f => simp [h,a,throw] at ran
      | ok x =>
        cases c : (noRuntimeCache x.size).run x <;> simp [h,a,c,throw,pure,Except.pure] at ran
        exact Or.inr (by rw [ran])
  · rw [if_neg gate] at ran
    exact .inl (Except.ok.inj ran).symm

theorem published (enrolled : providerCheck? src a.replacements = some check)
    (first : checkedProvider src a.replacements page = .ok candidate)
    (ran : cacheRemovalPublication src candidate (replacementAlternative a src) false = .ok out) :
    check out = .ok () := by
  change cachePublication src candidate (replacementAlternative a src) = .ok out at ran
  rcases winner ran with rfl | alt
  · exact preferred enrolled first
  · exact alternative enrolled alt

#print axioms published
end CacheTerminal
