import FiniteNeed

namespace ElfDenotation.FiniteNeed

/-- The distinguished probe executes after a prefix of continuing misses. -/
def First (probe : C → Probe F) (cs : List C) (stop : Probe F) : Prop :=
  ∃ pre c post, cs = pre ++ c :: post ∧ probe c = stop ∧ ∀ x ∈ pre, probe x = .continue

def reply : Except F Nat → Outcome F
  | .error e => .failed e
  | .ok x => .chosen x

def stopping : Except F Nat → Probe F
  | .error e => .fatal e
  | .ok x => .hit x

end ElfDenotation.FiniteNeed
