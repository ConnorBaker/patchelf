import MovedSource
open Patchelf Elf ClassView StoredNeeded I386Image MappedPathSet PoolSource PoolIndex Staged
namespace Moved
abbrev Pools := List (PathNameRole × Span)
abbrev Occurrences := List (ByteArray × Span)
def poolsAt (b : SourceReads.File) (source : PathNameSource) : Except String (List (PathNameRole × Span)) := do
  let v := source.view
  let mut out := []
  for role in source.linked do
    for dyn in v.sections do
      if dyn.kind == 6 && dyn.file == role.extent then
        let some pool := v.sections[dyn.link]? | throw "invalid cleanup pool link"
        if b.window pool.file == role.pool then out := (role,pool.file)::out
  for (_,roles) in source.worlds do
    for role in roles do
      let addr ← dynamicValue role.rows 5 "ambiguous cleanup pool" "missing cleanup pool"
      let area ← b.origin v role.layers addr role.pool.size
      need (b.window area == role.pool) "cleanup pool origin differs"
      out := (role,area)::out
  return out

theorem pools_actual : poolsAt (SourceReads.actual bs) target = pools bs target := rfl

def front (b : SourceReads.File) (target : PathNameSource) (initial : List Span)
    (oldPools targetPools : Pools) : Except String (Occurrences × List Span) := do
  let mut reads := initial
  for role in target.linked do reads := role.extent::reads
  for (_,roles) in target.worlds do
    for role in roles do
      for i in [:role.rows.size+1] do
        reads := (← b.origin target.view role.layers
          (role.extent.pos+i*target.view.format.dynamic.size) target.view.format.dynamic.size)::reads
  let newPools := targetPools
  let mut occurrences : List (ByteArray × Span) := []
  for (role,area) in oldPools do
    for (tg,idx) in role.rows do
      if !pathTag tg then continue
      let some old := (StringTable.mk role.pool).lookup idx | continue
      occurrences := (old,⟨area.pos+idx,old.size⟩)::occurrences
  -- A corresponding elected pool may copy the old prefix to another location.
  -- Enroll only its source-indexed, byte-equal complete old occurrence.
  if oldPools.length == newPools.length then
    for ((oldRole,_),(newRole,area)) in oldPools.zip newPools do
      for (tg,idx) in oldRole.rows do
        if !pathTag tg then continue
        let some old := (StringTable.mk oldRole.pool).lookup idx | continue
        if newRole.pool.extract idx (idx+old.size+1) == old.push 0 then
          occurrences := (old,⟨area.pos+idx,old.size⟩)::occurrences
  occurrences := occurrences.eraseDups.filter fun (old,area) =>
      b.window ⟨area.pos,old.size+1⟩ == old.push 0
  return (occurrences,reads)

def runs (b : SourceReads.File) (target : PathNameSource) (targetPools : Pools)
    (occurrences : Occurrences) (initial : List Span) : E (Words × List Span) := do
  let mut reads := initial
  for (role,pool) in targetPools do
    for (_,old) in occurrences do
      reads := spellingReadsAt role.pool pool old (roleNames target role true) ++ reads
  let mut words := []
  for (old,area) in occurrences do
    let mut start := none
    for i in [:old.size+1] do
      let pos := area.pos+i
      let clear := i < old.size && pos < b.size && b.byte pos == old[i]? &&
        !reads.any (fun r => r.pos ≤ pos && pos < r.pos+r.len)
      if clear then start := some (start.getD pos)
      else if let some lo := start then
        let span := Span.mk lo (pos-lo)
        let bytes := rewritePathRange (b.window span) 0 span.len
          (ByteArray.mk (Array.replicate (span.len+1) 0))
        words := (span,bytes)::words
        start := none
  return (words,reads)
end Moved
