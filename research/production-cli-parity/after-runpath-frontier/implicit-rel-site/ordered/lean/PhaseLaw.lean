import SourcePhase
namespace I386CountedRelative
/-- A source-only consistency check licenses the finite representative. -/
theorem phase_useful (observed : List (Nat × Nat)) (bias : Nat)
    (consistent : initialWords (observed.map Prod.fst) (materialize observed) = observed) :
    phase observed bias = .ok (
      (run bias (observed.map Prod.fst) (materialize observed)).1,
      initialWords (observed.map Prod.fst) (run bias (observed.map Prod.fst) (materialize observed)).2) := by
  simp [phase,consistent,bind,pure,Except.bind,Except.pure]

/-- Any actual initial memory realizing the elected words has this execution observation. -/
theorem phase_of_memory (observed : List (Nat × Nat)) (bias : Nat) (m : Memory)
    (consistent : initialWords (observed.map Prod.fst) (materialize observed) = observed)
    (memory : initialWords (observed.map Prod.fst) m = observed) :
    phase observed bias = .ok (
      (run bias (observed.map Prod.fst) m).1,
      initialWords (observed.map Prod.fst) (run bias (observed.map Prod.fst) m).2) := by
  rw [phase_useful observed bias consistent]
  obtain ⟨_,trace,final⟩ := run_of_observation bias _ _ (materialize observed) m
    (consistent.trans memory.symm)
  rw [trace,final]
end I386CountedRelative
#print axioms I386CountedRelative.phase_of_memory
