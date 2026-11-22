module
public import Patchelf.CLI.PathOccurrences
@[expose] public section
open Patchelf Patchelf.Elf ClassView MappedPathSet Patchelf.CLI.PathOccurrences
namespace OccurrenceOrder
theorem grows {src v r linked raw force out} (h : roleGoal src v r linked raw force = .ok out) :
    r.strings.size ≤ out.size := by
  unfold roleGoal at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals simp only [Except.ok.injEq, reduceCtorEq] at h
  all_goals first | contradiction | (subst out; simp [Array.set!])
