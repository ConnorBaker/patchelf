import DirectSlotPrefix
import RuntimeEntryMeaning
namespace ElfDenotation.DirectSlot
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore UsefulConstruction StrippedRemoval TrailingReactivation RequestedEffects
open SharedDynamicFormat DirectSpecification SharedLoadGeometry

/-- Exact entry observation obtained by interpreting the same semantic source pool after the single append. -/
theorem entry_append {first : NameOnly.RuntimeCore.Dynamic} (before : DirectBoundary.Boundary src) (mode : PathMode)
    (name : readText src before.image.dynamic.pool.offset before.image.dynamic.pool.size first.2.1.val=.ok text)
    (targetPool : decodePool dynamicOwners dst before.image.programs (before.image.dynamic.rows ++ [row mode first])=.ok before.image.dynamic.pool)
    (sz : dst.size=src.size)
    (frame : ∀ j : Fin before.image.dynamic.pool.size,
      dst.byte (before.image.dynamic.pool.offset+j.val)=src.byte (before.image.dynamic.pool.offset+j.val))
    (h : runtimeHeader dst=.ok (before.image.order,before.image.header))
    (ps : readPrograms dst before.image.order before.image.header=.ok before.image.programs)
    (walk : readDynamic dst before.image.order before.image.programs=.ok (before.image.dynamic.rows ++ [row mode first])) :
    runtimeEntries dst=.ok (entriesMeaning before.image ++ [⟨mode.tag,some text,0⟩]) := by
  have decoded := decode_sound dynamicOwners (NeededSourceFacts.source_payload before)
  obtain ⟨_,old,mapped,off⟩ := decodePool_sound dynamicOwners decoded.2.1
  have fields := mapExtent_fields mapped
  have same (i t) (x : readText src before.image.dynamic.pool.offset before.image.dynamic.pool.size i=.ok t) :
      readText dst before.image.dynamic.pool.offset before.image.dynamic.pool.size i=.ok t :=
    readText_shift src dst _ _ _ _ i t x (by rfl) (by rw [sz,←off,←fields.2]; exact old.fits) frame
  have string : stringTag mode.tag = true := by cases mode <;> rfl
  have append : decodeEntry dst before.image.dynamic.pool (row mode first) = .ok ⟨row mode first,some text⟩ := by
    simp [decodeEntry,string,row,same _ _ name,Bind.bind,Except.bind,Pure.pure,Except.pure]
  have reads := decodeEntries_transport (target := dst) (targetPool := before.image.dynamic.pool) decoded.2.2 same
  simp only [runtimeEntries,h,ps,SharedDynamicFormat.decode,walk,targetPool,List.mapM_append,reads,
    List.mapM_cons,List.mapM_nil,append,entriesMeaning,List.map_append,List.map_cons,List.map_nil,
    Bind.bind,Except.bind,Pure.pure,Except.pure]
  rfl

end ElfDenotation.DirectSlot
