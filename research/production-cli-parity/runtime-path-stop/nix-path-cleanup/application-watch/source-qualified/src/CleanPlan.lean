import ScrubWords
namespace Patchelf.Elf.ClassView.MappedPathSet
open StoredNeeded
def cleanupPlan (original : ByteArray) (before : PathNameSource) (current : ByteArray)
    (external : List Span := []) :
    Except String (Option (Words × List Span)) := do
  let some target ← pathNameSource current | throw "missing cleanup roles"
  if !(supported before && supported target && bounded before && bounded target) then return none
  let p ← prepare current target 29 false
  let mut reads := p.reads ++ external
  for (role,area) in ← pools current target do
    for span in spellingReads role.pool (roleNames target role true) do
      reads := ⟨area.pos+span.pos,span.len⟩::reads
  for role in target.linked do reads := role.extent::reads
  for (_,roles) in target.worlds do
    for role in roles do
      for i in [:role.rows.size+1] do
        reads := (← target.view.runtimeOrigin (some role.layers) current
          (role.extent.pos+i*target.view.format.dynamic.size) target.view.format.dynamic.size)::reads
  let oldPools ← pools original before
  let newPools ← pools current target
  let mut occurrences : List (ByteArray × Span) := []
  for (role,area) in oldPools do
    for (tag,index) in role.rows do
      if !pathTag tag then continue
      let some old := (StringTable.mk role.pool).lookup index | continue
      occurrences := (old,⟨area.pos+index,old.size⟩)::occurrences
  -- A corresponding elected pool may copy the old prefix to another location.
  -- Enroll only its source-indexed, byte-equal complete old occurrence.
  if oldPools.length == newPools.length then
    for ((oldRole,_),(newRole,area)) in oldPools.zip newPools do
      for (tag,index) in oldRole.rows do
        if !pathTag tag then continue
        let some old := (StringTable.mk oldRole.pool).lookup index | continue
        if newRole.pool.extract index (index+old.size+1) == old.push 0 then
          occurrences := (old,⟨area.pos+index,old.size⟩)::occurrences
  let words ← scrubWords current reads occurrences
  return some (words,reads)


def realize (current : ByteArray) : Option (Words × List Span) → Except String ByteArray
  | none => .ok current
  | some (words,reads) => DynamicRows.write current words reads

private theorem bind_same {m : Except String α} {a b : α → Except String β}
    (h : ∀ v, a v = b v) : (m >>= a) = (m >>= b) := by rw [funext h]

attribute [local irreducible] pathNameSource prepare pools DynamicRows.write
set_option maxRecDepth 4000 in
theorem realize_plan :
    (cleanupPlan original before current external >>= realize current) =
      cleanup original before current external := by
  unfold cleanupPlan cleanup scrubWords
  rw [bind_assoc]
  apply bind_same
  intro input
  cases input with
  | none => rfl
  | some target =>
    by_cases ok : (!(supported before && supported target && bounded before && bounded target)) = true
    · simp only [ok,if_true]; rfl
    · simp only [ok,Bool.false_eq_true,if_false,pure_bind,bind_assoc]
      repeat' (apply bind_same; intro value; dsimp only)
      rename_i p l r rr reads old new
      cases old.length == new.length <;> simp only [Bool.false_eq_true,if_false,if_true,bind_assoc,pure_bind]
      all_goals repeat' (apply bind_same; intro value)
      all_goals rfl
end Patchelf.Elf.ClassView.MappedPathSet
#print axioms Patchelf.Elf.ClassView.MappedPathSet.realize_plan
