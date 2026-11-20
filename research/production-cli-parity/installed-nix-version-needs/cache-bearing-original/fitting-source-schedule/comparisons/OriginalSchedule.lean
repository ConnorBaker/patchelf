import Patchelf.Elf.MappedPathSet
open Patchelf.Elf ClassView StoredNeeded MappedPathSet
namespace SlotComparison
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

def materials (src : ByteArray) : Except String (PathNameSource × List (PathNameRole × Span) × List Span) := do
  let some s ← pathNameSource src | throw "unsupported versioned path source"
  let resources ← versionResources src s
  let frames := (← prepare src s 29 false).reads ++ resources
  let mut tables := s.linked.toList.map (fun r => (r,r.extent))
  for (_,rs) in s.worlds do
    for r in rs do
      tables := (r,← s.view.runtimeOrigin (some r.layers) src r.extent.pos r.extent.len)::tables
  return (s,tables,frames)

def oldPlan (src : ByteArray) (area : Span) (slot : VersionSlot src) (mode : Nat) := do
  let (s,tables,frames) ← materials src
  versionModeAssignments src s area slot.span slot.bytes tables (slot.reads ++ frames) mode

private theorem ok_bind (a : α) (k : α → Except String β) : (Except.ok a >>= k) = k a := rfl

private theorem takeStep {r : Except String α} {f : α → Except String β}
    (hit : r >>= f = .ok z) : ∃ x, r = .ok x ∧ f x = .ok z := by
  cases r with
  | error => contradiction
  | ok a => exact ⟨a,rfl,hit⟩

theorem produced_schedule {src old text : ByteArray} {i : Nat} {area : Span}
    {z : {a : VersionSlot src // SlotFrom area i old text a}}
    (produced : versionSlotFrom src area i old text = .ok z) :
    z.val.schedule tag = oldPlan src area z.val tag := by
  unfold versionSlotFrom at produced
  obtain ⟨⟨source,hs⟩,_,p⟩ := takeStep produced
  cases source with
  | none => change Except.error _ = Except.ok _ at p; cases p
  | some s =>
    obtain ⟨_,_,p⟩ := takeStep p
    obtain ⟨_,_,p⟩ := takeStep p
    obtain ⟨_,_,p⟩ := takeStep p
    obtain ⟨⟨resources,rs⟩,_,p⟩ := takeStep p
    obtain ⟨pl,prep,p⟩ := takeStep p
    obtain ⟨_,_,p⟩ := takeStep p
    obtain ⟨tables,tab,p⟩ := takeStep p
    obtain ⟨_,_,p⟩ := takeStep p
    obtain ⟨_,_,p⟩ := takeStep p
    have mat : materials src = .ok (s,tables,pl.reads ++ resources) := by
      unfold materials
      simp only [hs,rs,prep,ok_bind]
      dsimp only at tab
      rw [tab]
      rfl
    extract_lets at p
    split at p
    · cases p
      simp only [oldPlan,mat,ok_bind]
      rfl
    · change Except.error _ = Except.ok _ at p; cases p
end SlotComparison
#print axioms SlotComparison.produced_schedule
