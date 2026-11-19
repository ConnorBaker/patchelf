import SharedDocument
namespace ElfDenotation.TypedGapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument NameOnly.RuntimeCore

/-- Compose the actual document readers, preserving their dependent output identities. -/
theorem read_image (target : Buffer) (order : ByteOrder) (h : HeaderValues .elf64)
    (ps : List Program) (payload : SharedDynamicFormat.Payload) (ranges : List (Extent target ps))
    (sections : SharedSectionFormat.Payload) (layout : LayoutCompatibility ps sections payload.rows)
    (selected : Option OwnerCatalogue.FamilySelection) (versions : List Versions.NeedRecord)
    (headerRead : runtimeHeader target = .ok (order,h))
    (programRead : readPrograms target order h = .ok ps)
    (payloadRead : SharedDynamicFormat.decode dynamicOwners target order ps = .ok payload)
    (rangeRead : opaqueRanges target ps payload.rows = .ok ranges)
    (sectionRead : SharedSectionFormat.decodeOwnedWith sectionOwners target order h payload.pool.address
      payload.pool.offset payload.pool.size = .ok sections)
    (layoutRead : checkLayout ps sections payload.rows = .ok layout)
    (familyRead : OwnerCatalogue.selectFamily OwnerCatalogue.need target ps payload.rows sections.rows sections.names
      payload.pool.address payload.pool.offset payload.pool.size = .ok selected)
    (versionRead : (match selected with
      | none => Except.ok []
      | some s => Versions.decodeBoth target order ⟨payload.pool.offset,payload.pool.size⟩ s.runtime
          ⟨payload.pool.offset,payload.pool.size⟩ s.sectionArea s.count) = .ok versions) :
    SharedDocument.decode target = .ok ⟨order,h,ps,payload,sections,layout,ranges.map
      (fun e => ⟨e.address,e.offset,e.size,extentBytes e⟩),versions,selected⟩ := by
  simp only [SharedDocument.decode,headerRead,programRead,payloadRead,rangeRead,sectionRead,layoutRead,familyRead,
    Bind.bind,Except.bind,Pure.pure,Except.pure]
  cases selected with
  | none => cases versionRead; rfl
  | some s => simp only at versionRead; simp only [versionRead]
end ElfDenotation.TypedGapInsertion
