import RelocationFrame
namespace ElfDenotation.RelocationNames
open Growth TypedRelocations
/-- A changed LOAD table may retain this role's mapping. Membership in the
same program list is immaterial to decoding its stored RELA rows. -/
theorem readRange_programs (r : RuntimeRoles.Range src order programs role)
    (newPrograms : List RuntimeRoles.Program)
    (mapping : mapped (RuntimeRoles.segments newPrograms) r.extent.address r.extent.size = .ok r.extent.offset)
    (size : dst.size = src.size)
    (same : ∀ i : Fin r.extent.size, dst.byte (r.extent.offset+i.val) = src.byte (r.extent.offset+i.val)) :
    ∃ fresh : RuntimeRoles.Range dst order newPrograms role,
      RuntimeRoles.readRange dst order newPrograms role r.extent.address r.extent.size = .ok fresh ∧
      fresh.rows = r.rows := by
  let e : RuntimeRoles.Extent src newPrograms :=
    ⟨r.extent.address,r.extent.offset,r.extent.size,r.extent.noWrap,mapping,r.extent.fits⟩
  let r' : RuntimeRoles.Range src order newPrograms role := ⟨e,r.rows,r.decoded⟩
  exact readRange_frame r' size same
end ElfDenotation.RelocationNames
