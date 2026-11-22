import Patchelf.Elf.MappedPathSet
open Patchelf Elf ClassView StoredNeeded
namespace RoleAppend

/-- Per-ordinal goals can differ even when this scalar field has one physical origin. -/
theorem nameAt {k : Nat} {sites : Array PathIndex} {site owner : PathIndex} (selection : PathIndex.choose sites text owner goals = some i)
    (number : sites[k]? = some site) (wanted : goals[k]? = some goal)
    (shared : site.field = owner.field) (plain : site.counted = none) :
    site.pool.lookup i = some goal := by
  have member : (site, k) ∈ sites.zipIdx := by
    simpa using (Array.mk_add_mem_zipIdx_iff_getElem? (k := 0) |>.mpr number)
  have equalField : (site.field == owner.field) = true := by
    rw [shared]
    change (owner.field.pos == owner.field.pos && owner.field.len == owner.field.len) = true
    simp
  have inGroup : (site,goal) ∈ PathIndex.windows sites text owner.field goals := by
    apply Array.mem_filterMap.mpr
    exact ⟨(site,k),member,by simp [equalField,wanted]⟩
  have fits := PathIndex.choose_sound selection
  have same := Array.all_eq_true_iff_forall_mem.mp fits (site,goal) inGroup
  simp [plain,Site.matchesWindows_eq] at same
  cases h : site.pool.lookup i with
  | none => simp [Site.names,h] at same
  | some b => simpa [Site.names,h] using same

theorem originalAndFramed {k : Nat} {sites : Array PathIndex} {site owner : PathIndex} {area : Span} (res : PathIndex.Resources f src text sites allowed picked fixed frame goals)
    (pickedOwner : (owner,i) ∈ picked) (number : sites[k]? = some site) (wanted : goals[k]? = some goal)
    (shared : site.field = owner.field) (plain : site.counted = none)
    (backing : area ∈ frame) (original : area.bytes src = site.pool.bytes) :
    site.pool.lookup i = some goal ∧
    (StringTable.mk (area.bytes (emit src (PathIndex.words f picked ++ fixed)))).lookup i = some goal := by
  have old := nameAt (PathIndex.choose_of_candidate (res.1.2 owner i pickedOwner).1) number wanted shared plain
  exact ⟨old,by rw [assignPathIndices_frame res backing,original];exact old⟩
end RoleAppend
