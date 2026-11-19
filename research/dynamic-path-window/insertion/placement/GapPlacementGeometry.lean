import GapLoadGeometry
namespace ElfDenotation.GapPlacementGeometry
open Growth Growth.FormatSpec NameOnly.RuntimeCore SharedLoadGeometry GapInsertion GapLoadGeometry
variable (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps)
include c

omit c in
theorem covered : (requestedDynamicSize before mode path) ≤ rw.fileSize.val+(sourceBacking true source before mode path rw relro wi li) := by
  have inside := AlignedBacking.interior_bound (address := rw.address.val) (size := (requestedDynamicSize before mode path))
    (inside := prefixSlack source before.image rw relro wi li (requestedDynamicSize before mode path))
    (alignment := SectionVersions.field before.image.layout.sectionRow .alignment)
  change (requestedDynamicSize before mode path)-(sourceBacking true source before mode path rw relro wi li) ≤ prefixSlack source before.image rw relro wi li (requestedDynamicSize before mode path) at inside
  have prefixBound : prefixSlack source before.image rw relro wi li (requestedDynamicSize before mode path) ≤
      min (requestedDynamicSize before mode path) (min rw.fileSize.val
        (min rw.memorySize.val (min relro.fileSize.val relro.memorySize.val))) := by
    unfold prefixSlack
    exact (List.takeWhile_prefix ..).length_le.trans_eq List.length_range
  omega

theorem memoryGap : ∀ p ∈ before.image.programs, p.kind.val = 1 → p ≠ rw → 0 < p.fileSize.val →
    p.address.val+p.memorySize.val ≤ rw.address.val-(sourceBacking true source before mode path rw relro wi li) ∨ rw.address.val-(sourceBacking true source before mode path rw relro wi li)+(requestedDynamicSize before mode path) ≤ p.address.val := by
  intro p member load notRW positive
  have fact := List.all_eq_true.mp c.memoryWindows p member
  simp only [load,bne_self_eq_false,Bool.false_or,Bool.and_eq_true] at fact
  have apart : apart (rw.address.val-(sourceBacking true source before mode path rw relro wi li)) (requestedDynamicSize before mode path) p.address.val p.memorySize.val = true := by
    by_cases interior : 0 < (requestedDynamicSize before mode path)-(sourceBacking true source before mode path rw relro wi li)
    · simpa only [interior,↓reduceIte,show (p == rw) = false from by simp [notRW],Bool.false_or] using fact.2
    · simpa only [interior,↓reduceIte] using fact.2
  have sizes := GapSourceGeometry.source_load_sizes before p member load
  have width : 0 < (requestedDynamicSize before mode path) := GapSourceGeometry.dynamicPositive
  simp only [GapInsertion.apart,decide_eq_true_eq] at apart
  omega

theorem poolGap : rx.address.val+rx.fileSize.val+(requestedPoolSize before mode path) ≤ rw.address.val-(sourceBacking true source before mode path rw relro wi li) ∨
    rw.address.val-(sourceBacking true source before mode path rw relro wi li)+(requestedDynamicSize before mode path) ≤ rx.address.val+rx.fileSize.val := by
  have fact := c.regionsSeparate
  have width : 0 < (requestedDynamicSize before mode path) := GapSourceGeometry.dynamicPositive
  have pool : 0 < (requestedPoolSize before mode path) := by
    simp [requestedPoolSize,SharedDocument.pathTexts,SharedDocument.textBytes]
    omega
  simp only [Bool.and_eq_true,GapInsertion.apart,decide_eq_true_eq] at fact
  omega

theorem mapping (actual : List Program)
    (shape : List.Forall₂ (LoadShape rw rx wi ri (sourceBacking true source before mode path rw relro wi li) (requestedPoolSize before mode path)) before.image.programs.zipIdx actual) :
    mapped (segments actual) (rw.address.val-(sourceBacking true source before mode path rw relro wi li)) (requestedDynamicSize before mode path) = .ok (rw.offset.val-(sourceBacking true source before mode path rw relro wi li)) := by
  apply GapLoadGeometry.mapping before.image.programs actual rw rx wi ri (sourceBacking true source before mode path rw relro wi li) (requestedPoolSize before mode path) (requestedDynamicSize before mode path) shape c.rwSelected
  · exact List.mk_mem_zipIdx_iff_getElem?.mp
      (GapSourceGeometry.selected_mem (test := fun p => p.kind.val == 1 && p.flags.val == 5) c.rxSelected).1
  · exact GapSourceGeometry.source_load_sizes before
  · exact memoryGap c
  · exact poolGap c
  · exact GapSourceGeometry.dynamicPositive
  · exact covered
theorem extent (target : Buffer) (actual : List Program) (sameSize : target.size = source.size)
    (shape : List.Forall₂ (LoadShape rw rx wi ri
      (sourceBacking true source before mode path rw relro wi li) (requestedPoolSize before mode path))
      before.image.programs.zipIdx actual) :
    ∃ found : Extent target actual,
      mapExtent target actual (rw.address.val-sourceBacking true source before mode path rw relro wi li)
        (requestedDynamicSize before mode path) = .ok found ∧
      found.offset = rw.offset.val-sourceBacking true source before mode path rw relro wi li := by
  have selected := GapSourceGeometry.selected_mem
    (test := fun p => p.kind.val == 1 && p.flags.val == 6) c.rwSelected
  have member := List.fst_mem_of_mem_zipIdx selected.1
  have load : rw.kind.val = 1 := by
    have facts : rw.kind.val = 1 ∧ rw.flags.val = 6 := by simpa using selected.2
    exact facts.1
  have read := (UsefulConstruction.source_row_stages before).2.1
  have valid : (before.image.programs.all fun row => row.kind.val != 1 ||
      (row.fileSize.val ≤ row.memorySize.val && row.offset.val+row.fileSize.val ≤ source.size &&
        row.address.val+row.memorySize.val ≤ 2^64)) = true := by
    by_contra invalid
    simp only [readDynamic,ElfDenotation.require,ite_eq_right invalid,Bind.bind,Except.bind] at read
    cases read
  have bounds := List.all_eq_true.mp valid rw member
  simp only [load,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at bounds
  have room := c.affine
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at room
  have coverage := covered (source := source) (before := before) (mode := mode) (path := path)
    (rw := rw) (relro := relro) (wi := wi) (li := li)
  have addressRoom : sourceBacking true source before mode path rw relro wi li ≤ rw.address.val := room.1.1.1.1.2
  have offsetRoom : sourceBacking true source before mode path rw relro wi li ≤ rw.offset.val := room.1.1.1.1.1.2
  let found : Extent target actual :=
    ⟨rw.address.val-sourceBacking true source before mode path rw relro wi li,
     rw.offset.val-sourceBacking true source before mode path rw relro wi li,
     requestedDynamicSize before mode path, by omega, mapping c actual shape, by omega⟩
  exact ⟨found,mapExtent_complete found,rfl⟩
end ElfDenotation.GapPlacementGeometry
