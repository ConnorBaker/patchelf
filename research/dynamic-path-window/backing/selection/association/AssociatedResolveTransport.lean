import AssociatedDynamic
import RoleFacts
namespace ElfDenotation.AssociatedDynamic
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore NameOnly.RuntimeCore SectionVersions
private theorem filtered_indices (rows : List Section) :
    ((rows.zipIdx.filter fun item => field item.1 .kind == 6).map Prod.snd) =
      (((rows.map fun r => field r .kind).zipIdx.filter fun item => item.1 == 6).map Prod.snd) := by
  simp only [List.zipIdx_map,List.filter_map,List.map_map,Function.comp_def]
  rfl

/-- Ordered kinds select the same numeric DYNAMIC occurrence; the linked row
is selected through the original numeric link. Target endpoint checks are derived. -/
theorem resolve_transport
    {rows targetRows : List Section} {dynamic pool : Editor.Selection}
    (selected : (rows.zipIdx.filter fun item => field item.1 .kind == 6) = [(dynamic.row,dynamic.index)])
    (poolIndex : pool.index = field dynamic.row .link)
    (kinds : targetRows.map (fun r => field r .kind) = rows.map (fun r => field r .kind))
    (dynamicAt : targetRows[dynamic.index]? = some dynamicRow)
    (poolAt : targetRows[pool.index]? = some poolRow)
    (link : field dynamicRow .link = field dynamic.row .link)
    (poolKind : field poolRow .kind = 3) (poolPositive : 0 < field poolRow .fileSize)
    (poolFit : field poolRow .offset+field poolRow .fileSize ≤ target.size)
    (poolWord : field poolRow .offset+field poolRow .fileSize ≤ 2^64)
    (first : target.byte (field poolRow .offset) = 0)
    (last : target.byte (field poolRow .offset+field poolRow .fileSize-1) = 0)
    (positive : 0 < field dynamicRow .fileSize)
    (fit : field dynamicRow .offset+field dynamicRow .fileSize ≤ target.size)
    (word : field dynamicRow .offset+field dynamicRow .fileSize ≤ 2^64)
    (stride : field dynamicRow .fileSize%16 = 0) (entry : field dynamicRow .entrySize = 16) :
    resolve target targetRows = .ok (⟨dynamic.index,dynamicRow⟩,⟨pool.index,poolRow⟩) := by
  have indices : ((targetRows.zipIdx.filter fun item => field item.1 .kind == 6).map Prod.snd) = [dynamic.index] := by
    rw [filtered_indices,kinds,←filtered_indices,selected]
    rfl
  obtain ⟨pair,selectedTarget,indexEq⟩ := List.map_eq_singleton_iff.mp indices
  have pairMem : pair ∈ targetRows.zipIdx := (List.mem_filter.mp (by rw [selectedTarget]; simp)).1
  have rowEq := List.mk_mem_zipIdx_iff_getElem?.mp pairMem
  have same : pair = (dynamicRow,dynamic.index) := by
    rcases pair with ⟨r,i⟩
    dsimp at indexEq
    subst i
    rw [dynamicAt] at rowEq
    cases rowEq
    rfl
  have linked : OwnerCatalogue.linkedRow targetRows dynamicRow = .ok poolRow := by
    simp [OwnerCatalogue.linkedRow,link,←poolIndex,poolAt]
  have checked : checkPool target poolRow = .ok () := by
    simp [checkPool,require,poolKind,poolPositive,poolFit,poolWord,last,Pure.pure,Except.pure]
  unfold resolve
  rw [selectedTarget,same]
  simp [linked,checked,require,first,positive,fit,word,stride,entry,link,←poolIndex,
    Bind.bind,Except.bind,Pure.pure,Except.pure]
end ElfDenotation.AssociatedDynamic
