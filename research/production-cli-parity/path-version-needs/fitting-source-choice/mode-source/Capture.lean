import OldOrigin
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI StoredNeeded MappedPathSet
namespace OriginalComparison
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

theorem converter {src old text : ByteArray} {i : Nat} {area : Span}
    {z : {a : VersionSlot src // SlotFrom area i old text a}}
    (produced : versionSlotFrom src area i old text = .ok z) :
    z.val.convert tag = (do let (words,reads) ← oldPlan src area z.val tag
                            DynamicRows.write src words reads) := by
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
      apply original
    · change Except.error _ = Except.ok _ at p; cases p
#print axioms converter
end OriginalComparison
