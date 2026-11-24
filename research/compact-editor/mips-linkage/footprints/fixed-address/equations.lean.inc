private theorem tagMask (v : Image) (tags : List Nat) (allowed : Row → Bool) :
    v.active.all (fun r => !tags.contains r.tag && allowed r) =
      (!tags.any v.has && v.active.all allowed) := by
  apply Bool.eq_iff_iff.mpr
  simp [Image.has]
  grind

private theorem fixedAlpha (v : Image) (b : ByteArray) : v.fixedPLT b 0x9026 = v.alphaPLT b := by
  rw [Image.fixedPLT,Image.alphaPLT,tagMask]
  apply Bool.eq_iff_iff.mpr <;> simp +decide <;> grind

private theorem fixedIA (v : Image) (b : ByteArray) : v.fixedPLT b 50 = v.itaniumPLT b := by
  rw [Image.fixedPLT,Image.itaniumPLT,tagMask]
  apply Bool.eq_iff_iff.mpr <;> simp +decide <;> grind

private theorem fixedClassic (v : Image) (b : ByteArray) (sp : Bool) :
    v.fixedPLT b (if sp then 18 else 42) = v.classicPLT b sp := by
  cases sp <;> (first | change v.fixedPLT b 42 = v.classicPLT b false | change v.fixedPLT b 18 = v.classicPLT b true) <;>
    simp only [Image.fixedPLT, Image.classicPLT, tagMask] <;>
    apply Bool.eq_iff_iff.mpr <;> simp +decide <;> grind

private theorem fixedDispatch (v : Image) (b : ByteArray) (m : Nat) : v.fixedPLT b m =
    ((m == 50 && v.itaniumPLT b) || ([18,42].contains m && v.classicPLT b (m == 18)) || (m == 0x9026 && v.alphaPLT b)) := by
  by_cases h : m = 50
  · subst m; simpa using fixedIA v b
  by_cases s : m = 18
  · subst m; simpa using fixedClassic v b true
  by_cases t : m = 42
  · subst m; simpa using fixedClassic v b false
  by_cases a : m = 0x9026
  · subst m; simpa using fixedAlpha v b
  simp [Image.fixedPLT,h,s,t,a]


private def before (v : Image) (b : ByteArray) : Nat → Bool
  | 18 => v.classicPLT b true
  | 42 => v.classicPLT b false
  | 50 => v.itaniumPLT b
  | 0x9026 => v.alphaPLT b
  | _ => false

private theorem profileEq : before = Image.fixedPLT := by
  funext v b m
  by_cases a : m = 50
  · subst m; exact (fixedIA ..).symm
  by_cases b' : m = 18
  · subst m; exact (fixedClassic v b true).symm
  by_cases c : m = 42
  · subst m; exact (fixedClassic v b false).symm
  by_cases d : m = 0x9026
  · subst m; exact (fixedAlpha ..).symm
  simp [before, Image.fixedPLT]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
private theorem sameRelocations : @Image.priorRelocations = @Image.relocations := by
  change (@usingRelocs before) = (@usingRelocs Image.fixedPLT)
  rw [profileEq]

private theorem sameOperands : Image.priorOperands = Image.operands := by
  let old (v : Image) (b : ByteArray) (m : Nat) (p : Bool) :=
    p || (m == 50 && v.itaniumPLT b) || ([18,42].contains m && v.classicPLT b (m == 18)) ||
      (m == 0x9026 && v.alphaPLT b)
  let new (v : Image) (b : ByteArray) (m : Nat) (p : Bool) := p || v.fixedPLT b m
  have h : old = new := by
    funext v b m p
    simp only [old,new,fixedDispatch,Bool.or_assoc]
  change usingOperands old (@Image.priorRelocations) = usingOperands new (@Image.relocations)
  rw [h, sameRelocations]

private theorem sameReads : Image.priorRelocationReads = Image.relocationReads := by
  exact congrArg usingReads sameRelocations

private theorem sameMemory : @priorMemorySupport = @memorySupport := by
  exact congrArg (@usingMemory) sameReads

#print axioms sameRelocations
#print axioms sameOperands
#print axioms sameMemory
