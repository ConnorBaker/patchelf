import SourceSectionTable
namespace ElfDenotation.NamedSectionTable
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument SectionVersions
open NameOnly.RuntimeCore ScheduleAudit ScheduleMaterialization SharedDefinitionProbe UsefulConstruction GapInsertion
open TypedGapInsertion

theorem byte_of_authority
    (c : PlacementConditions reuse source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (built : scheduleWithReuse reuse source before mode path = .ok w) :
    let backing := sourceBacking reuse source before mode path rw relro wi li
    let d : Location := ⟨rw.offset.val-backing,rw.address.val-backing,requestedDynamicSize before mode path,0⟩
    let p : Location := ⟨rx.offset.val+rx.fileSize.val,rx.address.val+rx.fileSize.val,requestedPoolSize before mode path,0⟩
    let pairs := (sourceFields reuse source before mode path rx rw relro ri wi li di sym got ss ps).drop 17
    ∀ q wanted, q < source.size → byteAuthority before pairs d p q wanted = true → wordAt source w q = wanted := by
  intro backing d p pairs q wanted inside authority
  obtain ⟨prep,_,comp,_,writes,programs,post,rows,pool,hwrite,act,hpht,hsuf,hrows,hpool,hpost⟩ := payload_schedule c
  have pSize : prep.val.pool.bytes.size = p.size := prep.property.pool_size
  have dSize : comp.wireRows.length*16 = d.size := by
    change comp.wireRows.length*16 = requestedDynamicSize before mode path
    rw [TerminatedDynamic.wireRows_length,prep.property.count]; rfl
  have count : programs.length = before.image.programs.length := by
    have rel := (List.mapM_eq_ok_iff_forall₂.mp act).length_eq
    simpa only [List.length_zipIdx] using rel.symm
  have same : writes = w := Except.ok.inj (hwrite.symm.trans built)
  subst w
  simp only [byteAuthority,Bool.and_eq_true] at authority
  rcases authority with ⟨⟨⟨phtFree,dFree⟩,poolFree⟩,scalar⟩
  have read := point_license source before.image.order pairs _ comp.wireRows _ writes.pht post rows pool
      hpht hpost hrows hpool (fun q hq => c.scalarResources q (List.mem_of_mem_drop hq))
      inside (by simpa only [List.length_map,count] using phtFree) (by simpa only [dSize] using dFree)
      (by simpa only [pSize] using poolFree) scalar
  simpa only [←hsuf] using read
end ElfDenotation.NamedSectionTable
