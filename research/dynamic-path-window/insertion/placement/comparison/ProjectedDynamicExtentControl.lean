import ProjectedDynamicExtent
namespace ElfDenotation.ProjectedDynamicExtentControl
open Growth Growth.FormatSpec NameOnly.RuntimeCore ProjectedDynamicExtent
private def rx : Program :=
  ⟨⟨1,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,
    ⟨700,by decide⟩,⟨700,by decide⟩,⟨8,by decide⟩⟩
private def rw : Program :=
  ⟨⟨1,by decide⟩,⟨6,by decide⟩,⟨968,by decide⟩,⟨968,by decide⟩,⟨968,by decide⟩,
    ⟨332,by decide⟩,⟨332,by decide⟩,⟨8,by decide⟩⟩
private def target : Buffer := ⟨2048,fun _ => 0⟩

/-- D=128, backing=32, old RW filesize=300. Mapping does not require D=backing. -/
theorem different_sizes : ∃ extent : Extent target [rx,rw],
    mapExtent target [rx,rw] 968 128 = .ok extent ∧ extent.offset = 968 := by
  refine elected_extent target [rx] [] rw (oldAddress:=1000) (oldOffset:=1000)
    (oldSize:=300) (backing:=32) (width:=128) rfl rfl rfl rfl (by decide) ?_ (by decide) (by decide)
  intro p member _
  simp only [List.append_nil,List.mem_singleton] at member
  subst p
  decide

/-- A complete span larger than the enlarged RW file backing is rejected. -/
theorem coverage_negative : mapExtent target [rx,rw] 968 333 =
    .error "virtual range has no unique file-backed LOAD mapping" := by rfl

/-- Foreign LOAD [1000,1200) overlaps [968,1096), but does not contain it. -/
private def overlap : Program :=
  { rw with offset := ⟨1000,by decide⟩, address := ⟨1000,by decide⟩, fileSize := ⟨200,by decide⟩ }

theorem partial_overlap : ∃ extent : Extent target [overlap,rw],
    mapExtent target [overlap,rw] 968 128 = .ok extent ∧ extent.offset = 968 := by
  refine elected_extent target [overlap] [] rw (oldAddress:=1000) (oldOffset:=1000)
    (oldSize:=300) (backing:=32) (width:=128) rfl rfl rfl rfl (by decide) ?_ (by decide) (by decide)
  intro p member _
  simp only [List.append_nil,List.mem_singleton] at member
  subst p
  decide

/-- Duplicate occurrences remain ambiguous even when they compute the same offset. -/
theorem duplicate_negative : mapExtent target [rw,rw] 968 128 =
    .error "virtual range has no unique file-backed LOAD mapping" := by rfl

#eval (mapExtent target [rx,rw] 968 128).map (·.offset)
#eval (mapExtent target [rx,rw] 968 333).map (·.offset)
#eval (mapExtent target [overlap,rw] 968 128).map (·.offset)
#eval (mapExtent target [rw,rw] 968 128).map (·.offset)
end ElfDenotation.ProjectedDynamicExtentControl
