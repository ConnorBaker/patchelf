import ShrinkPayloadRead
import ShrinkDescriptorRoles
import DynamicRootSelection
namespace ElfDenotation.SameRootShrink
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore LocalRoles RoleCore UsefulConstruction
open SharedDocument SharedLoadGeometry GapInsertion TypedGapInsertion

private theorem table_clear (layout : TableLayout before idx) :
    MetadataClear before idx before.image.layout.program.offset.val (before.image.layout.program.fileSize.val-16) := by
  intro pair member
  simp only [sizeFields,List.mem_cons,List.not_mem_nil,or_false] at member
  have hp := layout.beforeTail
  have hs := layout.afterTail
  rcases member with rfl|rfl|rfl <;> simp only [ApartSpan] <;> omega

/-- The emitted ELF header elects its own program table and DYNAMIC prefix.
    A source mapping at the shortened width is needed even when LOADs are unchanged. -/
theorem construct_read_dynamic (before : DirectBoundary.Boundary src) (s : Source before idx)
    (layout : TableLayout before idx)
    (owner : mapped (segments before.image.programs) before.image.layout.program.address.val
      (before.image.layout.program.fileSize.val-16) = .ok before.image.layout.program.offset.val) :
    ∃ t, construct src before = .ok t ∧ (do
      let (order,h) ← runtimeHeader t
      let ps ← readPrograms t order h
      readDynamic t order ps) = .ok before.image.dynamic.rows.tail := by
  let d := before.image.layout.program
  let n := d.fileSize.val-16
  let ps := updateOne before.image.programs idx (resizeProgram · n)
  obtain ⟨t,built,sz,head,programs,_⟩ := construct_tables before s layout
  obtain ⟨t',built',prefixRead⟩ := actual_prefix before s (table_clear layout)
  cases Except.ok.inj (built.symm.trans built')
  obtain ⟨rel,single⟩ := program_update before s n
  obtain ⟨old,oldRead,_,_,_⟩ := source_dynamic_extent before
  have fits := old.noWrap
  rw [(mapExtent_fields oldRead).1,(mapExtent_fields oldRead).2] at fits
  have room : d.address.val+n ≤ 2^64 := by dsimp [n,d]; omega
  have sizeFit : n < 2^64 := by
    have h : d.fileSize.val < 2^64 := d.fileSize.isLt
    dsimp [n]; omega
  have word : (UInt64.ofNat n).toFin.val = n := by
    change (UInt64.ofNat n).toNat = n
    simpa using sizeFit
  let extent : Extent t ps := ⟨d.address.val,d.offset.val,n,room,(rel.map_eq _ _).trans owner,by rw [sz];exact s.tailFits⟩
  have mapping : mapExtent t ps (resizeProgram d n).address.val (resizeProgram d n).fileSize.val = .ok extent := by
    change mapExtent t ps d.address.val (UInt64.ofNat n).toFin.val = .ok extent
    rw [word]
    exact mapExtent_complete extent
  have valid := (rel.all_valid t.size).trans (show _ = true by
    rw [sz]
    by_contra invalid
    have read := (source_row_stages before).2.1
    simp only [readDynamic,ElfDenotation.require,ite_eq_right invalid,Bind.bind,Except.bind] at read
    cases read)
  have selected := DynamicRootSelection.readDynamic_selected (order := before.image.order) valid single
    (Nat.le_refl _) mapping (by rfl)
  refine ⟨t,built,?_⟩
  simp only [head,Bind.bind,Except.bind,programs]
  rw [selected]
  change dynamicPrefix t before.image.order d.offset.val ((UInt64.ofNat n).toFin.val/16) = _
  rw [word]
  exact prefixRead
end ElfDenotation.SameRootShrink
