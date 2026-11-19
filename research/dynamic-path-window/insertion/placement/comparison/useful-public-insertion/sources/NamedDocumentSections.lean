import NamedDocumentPrefix
import NamedOwnedDecode
namespace ElfDenotation.TypedGapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore DirectSpecification UsefulConstruction GapInsertion NamedSectionTable

def dynamicPlace (rw : Program) (backing size : Nat) : Location :=
  ⟨rw.offset.val-backing,rw.address.val-backing,size,0⟩
def poolPlace (rx : Program) (size : Nat) : Location :=
  ⟨rx.offset.val+rx.fileSize.val,rx.address.val+rx.fileSize.val,size,0⟩

structure SectionPlacement (before : DirectBoundary.Boundary source) (writes : ProgramSchedule source.size)
    (d p : Location) : Prop where
  separated : UsefulSuccess.noSectionOverlap before.image = true
  table : TableResources before writes (dynamicIndex before) (poolIndex before) d p
  association : AssociationResources source writes d p

theorem document_sections
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (poolNoWrap : rx.address.val+rx.fileSize.val+requestedPoolSize before mode path ≤ 2^64)
    (writes : ProgramSchedule source.size)
    (prep : {edited // PreparedPathMeaning before (some (mode,path)) edited})
    (comp : TerminatedDynamic before prep.val.pool prep.val.dynamicPlans assignment)
    (action : GapProgramAction.rows rx rw relro ri wi li di (requestedPoolSize before mode path)
      (requestedDynamicSize before mode path) (sourceBacking true source before mode path rw relro wi li)
      before.image.programs = .ok programs)
    {dynamic : SharedDynamicFormat.Payload}
    (rows : dynamic.rows = comp.entries.map Entry.row)
    (pool : dynamic.pool = ⟨rx.address.val+rx.fileSize.val,rx.offset.val+rx.fileSize.val,prep.val.pool.bytes.size⟩) :
    let d := dynamicPlace rw (sourceBacking true source before mode path rw relro wi li) (requestedDynamicSize before mode path)
    let p := poolPlace rx (requestedPoolSize before mode path)
    SectionPlacement before writes d p →
    SharedSectionFormat.decodeOwnedWith sectionOwners (writes.emit source) before.image.order before.image.header
      dynamic.pool.address dynamic.pool.offset dynamic.pool.size = .ok (payload before d p) ∧
    ∃ layout : LayoutCompatibility programs (payload before d p) dynamic.rows,
      checkLayout programs (payload before d p) dynamic.rows = .ok layout ∧
      layout.binding = before.image.layout.binding ∧ layout.sectionRow = atLocation before.image.layout.sectionRow d := by
  intro d p res
  have ps := prep.property.pool_size
  change prep.val.pool.bytes.size = requestedPoolSize before mode path at ps
  have ds : (dynamic.rows.length+1)*16 = requestedDynamicSize before mode path := by
    rw [rows,List.length_map]
    simpa only [TerminatedDynamic.wireRows,List.length_append,List.length_map,List.length_singleton] using
      (show comp.wireRows.length*16 = requestedDynamicSize before mode path by
        rw [comp.wireRows_length,prep.property.count]; rfl)
  have geom := GapProgramAction.action_geometry c action poolNoWrap
  obtain ⟨chosen,single,offset,_,file,_⟩ := geom.2.2
  refine ⟨?_,?_⟩
  · rw [pool]
    simp only [ps]
    exact decode_owned (d := d) (p := p) before writes res.separated res.table res.association
  · obtain ⟨l,checked,_,binding,sectionEq⟩ := NamedSectionTable.layout before d p programs dynamic.rows chosen single offset
      (by rw [ds,file]) (by change _ ≤ requestedDynamicSize before mode path; exact ds.le)
      res.association.dynamicSize
    exact ⟨l,checked,binding,sectionEq⟩
end ElfDenotation.TypedGapInsertion
