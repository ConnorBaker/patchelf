import Patchelf.Elf.MappedPathSet
open Patchelf.Elf ClassView StoredNeeded MappedPathSet
namespace OriginalComparison
def versionModeAssignments (src : ByteArray) (s : PathNameSource) (area span : Span) (patch : ByteArray)
    (tables : List (PathNameRole × Span)) (frames : List Span) (tag : Nat) : Except String (StoredNeeded.Words × List Span) := do
  need (tag == 15 || tag == 29) "expected search-path mode"
  let v := s.view
  let mut cells := []
  let mut reads := outsideFields area [span] ++ frames
  for (role,extent) in tables do
    let some i := role.rows.findIdx? (fun row => pathTag row.1) | throw "missing selected path tag"
    let cell := v.format.dynamic.locate .tag (extent.pos+i*v.format.dynamic.size)
    need (role.rows[i]?.map Prod.fst == some (v.format.read src cell.pos cell.len)) "path tag backing differs"
    cells := cell::cells
    reads := outsideFields extent [cell] ++ reads
  let fields := cells.eraseDups
  let support := span::fields
  reads := (← objectProtectionAt src s (.ok support)) ++ reads
  for (_,roles) in s.worlds do
    for role in roles do
      for (addr,len,sites) in ← v.observeRelocationRows src (some role.layers) role.rows
          (fun _ a t operands => (a,t.records.size,operands)) do
        if len != 0 then reads := (← v.runtimeOrigin (some role.layers) src addr len)::reads
        reads := (sites.flatten.toList.filterMap id).map (fun pos => ⟨pos,1⟩) ++ reads
  let words := (span,patch)::fields.map fun cell => (cell,StoredNeeded.encode v.format cell.len tag)
  return (words,(reads.filter (fun r => support.any (·.overlaps r))).eraseDups)

theorem original (src : ByteArray) (s : PathNameSource) (area span : Span) (patch : ByteArray)
    (tables : List (PathNameRole × Span)) (frames : List Span) (tag : Nat) :
    writeVersionMode src s area span patch tables frames tag =
      (do let (w,r) ← versionModeAssignments src s area span patch tables frames tag
          DynamicRows.write src w r) := by
  unfold writeVersionMode versionModeAssignments
  simp only [bind_assoc,pure_bind]
  rfl
#print axioms original
end OriginalComparison
