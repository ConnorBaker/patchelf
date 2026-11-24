import File
open Editor Header Dynamic FileReading
namespace Released

/-- Old file objects that start at an elected retiring path and fit inside its former string. -/
def subscribed (p : Plan src req) := p.old.flatMap fun (i,raw) =>
  p.areas.filter fun a => a.len != 0 && a.pos == p.origin+i && a.len ≤ raw.size

def observed (p : Plan src req) :
    Option (PLift (∀ out, Framed (emit src p.writes) out p.areas →
      ∀ a ∈ subscribed p, a.bytes out = a.bytes src)) := do
  let ⟨ok⟩ ← verified (∀ a ∈ subscribed p, a.stop ≤ src.size ∧ Fit.projected src p.writes a = a.bytes src)
  return ⟨by
    intro out f a enrolled
    obtain ⟨_,_,m⟩ := List.mem_flatMap.mp enrolled
    obtain ⟨bounds,same⟩ := ok a enrolled
    exact (f.2 a (List.mem_filter.mp m).1 (Nat.le_trans bounds (Fit.emit_grows ..))).trans
      ((Fit.window src p.writes a bounds).trans same)⟩
end Released
#print axioms Released.observed
