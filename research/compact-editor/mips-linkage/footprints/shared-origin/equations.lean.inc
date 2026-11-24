set_option maxRecDepth 8192 in
private theorem sameRelocations (v : Image) (src : ByteArray) (count : Nat) (observe : Bool)
    (worlds : List Nat) (referent : Nat → E Area) :
    v.priorRelocations src count observe worlds referent = v.relocations src count observe worlds referent := by
  cases observe <;> rfl

set_option maxRecDepth 8192 in
private theorem sameOperands (v : Image) : v.priorOperands = v.operands := rfl

set_option maxRecDepth 8192 in
private theorem sameMemorySupport : priorMemorySupport = memorySupport := rfl

#print axioms sameRelocations
#print axioms sameOperands
#print axioms sameMemorySupport
