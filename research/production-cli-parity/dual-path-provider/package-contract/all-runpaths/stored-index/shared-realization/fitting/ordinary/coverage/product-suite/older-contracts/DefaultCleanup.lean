import Patchelf.Elf.MappedPathSet
namespace Patchelf.Elf.ClassView.MappedPathSet
open StoredNeeded
set_option maxHeartbeats 1500000
def originalCleanup (original : ByteArray) (before : PathNameSource) (current : ByteArray)
    (external : List Span := []) :
    Except String ByteArray := do
  let some target ← pathNameSource current | throw "missing cleanup roles"
  if !(supported before && supported target && bounded before && bounded target) then return current
  let p ← prepare current target 29 false
  let mut reads := p.reads ++ external ++ (← objectProtection current target)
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
  let mut words := []
  for (old,area) in occurrences do
    let mut start := none
    for i in [:old.size+1] do
      let pos := area.pos+i
      let clear := i < old.size && pos < current.size && current[pos]? == old[i]? &&
        !reads.any (fun r => r.pos ≤ pos && pos < r.pos+r.len)
      if clear then start := some (start.getD pos)
      else if let some lo := start then
        let span := Span.mk lo (pos-lo)
        let bytes := rewritePathRange (span.bytes current) 0 span.len
          (ByteArray.mk (Array.replicate (span.len+1) 0))
        words := (span,bytes)::words
        start := none
  DynamicRows.write current words reads

theorem sameDefault (src : ByteArray) (b : PathNameSource) (out : ByteArray) (ext : List Span) :
    cleanup src b out ext false = originalCleanup src b out ext := by
  cases p : pathNameSource out with
  | error msg => simp [cleanup, originalCleanup, p, Bind.bind, Except.bind]
  | ok target =>
    cases target with
    | none => simp [cleanup, originalCleanup, p, Bind.bind, Except.bind]
    | some t =>
      cases h : pools out t <;>
        simp [cleanup, originalCleanup, p, h, Bool.and_assoc, Pure.pure, Except.pure, Bind.bind, Except.bind] <;> rfl

theorem cleanup_function :
    (fun src b out ext => cleanup src b out ext false) = @originalCleanup := by
  funext src b out ext
  exact sameDefault src b out ext

def originalFinish (src : ByteArray) (source : PathNameSource) (text : ByteArray) (force : Bool)
    (candidate : ByteArray) (recover : Option (ByteArray → Except String ByteArray) := none) : Except String ByteArray := do
  let out := (originalCleanup src source candidate).toOption.getD candidate
  let inspect := check src source text force
  match inspect out with
  | .ok result => return result
  | .error first =>
    if let some alternative := recover then
      if let .ok result := alternative out >>= inspect then return result
    throw first

theorem finish_function : @finish = @originalFinish := by
  funext src b text force out recover
  unfold finish originalFinish
  rw [sameDefault] <;> rfl

#print axioms sameDefault
#print axioms cleanup_function
#print axioms finish_function
end Patchelf.Elf.ClassView.MappedPathSet
