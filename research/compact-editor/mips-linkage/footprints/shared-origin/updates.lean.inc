private theorem ordinaryStore (s : MemorySupport) (slot ref : Area) (target : Nat) (arm : Bool) :
    s.store slot [ref, ⟨target,1⟩] arm target =
    let ranges := slot :: ref :: ⟨target,1⟩ :: s.ranges
    MemorySupport.mk (if arm then ⟨target/2*2,1⟩ :: ranges else ranges) (slot :: s.destinations) := by
  cases arm <;> rfl

private theorem packedStore (s : MemorySupport) (slot : Area) (initial : Nat)
    (referent : Nat → E Area) (arm : Bool) :
    (do return s.store slot [← referent initial] arm initial) =
    (do let r ← referent initial
        let ranges := slot :: r :: s.ranges
        return MemorySupport.mk (if arm then ⟨initial/2*2,1⟩ :: ranges else ranges) (slot :: s.destinations) : E MemorySupport) := by
  cases h : referent initial <;> cases arm <;> rfl

#print axioms ordinaryStore
#print axioms packedStore
