import OldGeometry
open Editor Header Dynamic NeededGeometry FileReading
open private window from NeededGeometry
namespace ResidentDomain
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 2000 in
theorem fromOriginal {src desired e} (ok : original src desired = some e) :
    (Wheel.predicted src (assignment e.q e.pos e.v e.n)).isSome := by
  unfold original at ok
  obtain ⟨⟨tabs,hd⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨⟨f,dyn,str⟩,ho⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨q,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨old,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨checks⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨n,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨p,hp⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨l,hl⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨load,hload⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨refs,hr⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨bounds⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨free⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨keep⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨traces⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  exact fromGuards q hd ho hp hl hload bounds free keep traces
end ResidentDomain
