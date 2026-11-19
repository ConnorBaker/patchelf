import ScalarPHTReadback
import SourceLoadFields
import GapPlacementGeometry
import PoolLoadMapping
import DynamicRootSelection
import ScalarDynamicSelection
import SourceLoadValidity
namespace ElfDenotation.GapInsertion
open Growth Growth.FormatSpec NameOnly.RuntimeCore GapLoadDesired GapLoadGeometry SharedLoadGeometry

/-- Independently sourced byte compatibility realizes both mappings on ONE emitted PHT. -/
theorem construct_mapped_extents
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (memory : Bool)
    (kept : keepsBytes source before.image.order
      (sourceFields true source before mode path rx rw relro ri wi li di sym got ss ps) 0 64 = true)
    (compatible : ∀ item ∈ before.image.programs.zipIdx,
      ProgramColumnsCompatible source before.image.order (before.image.header.phoff.val+item.2*56)
        (sourceFields true source before mode path rx rw relro ri wi li di sym got ss ps)
        (loadColumns memory (item.1.kind.val == 1))
        (loadDesired rw rx wi ri (sourceBacking true source before mode path rw relro wi li)
          (requestedPoolSize before mode path) item))
    (poolNoWrap : rx.address.val+rx.fileSize.val+requestedPoolSize before mode path ≤ 2^64) :
    let actual := scalarProgramRows source before.image.order before.image.header
      (sourceFields true source before mode path rx rw relro ri wi li di sym got ss ps)
    ∃ target, constructWithReuse true source before mode path = .ok target ∧ target.size = source.size ∧
      runtimeHeader target = .ok (before.image.order,before.image.header) ∧
      readPrograms target before.image.order before.image.header = .ok actual ∧
      (∃ dynamic : Extent target actual,
        mapExtent target actual (rw.address.val-sourceBacking true source before mode path rw relro wi li)
          (requestedDynamicSize before mode path) = .ok dynamic ∧
        dynamic.offset = rw.offset.val-sourceBacking true source before mode path rw relro wi li) ∧
      (∃ pool : Extent target actual,
        mapExtent target actual (rx.address.val+rx.fileSize.val) (requestedPoolSize before mode path) = .ok pool ∧
        pool.offset = rx.offset.val+rx.fileSize.val) := by
  intro actual
  have rwSize : rw.fileSize.val+sourceBacking true source before mode path rw relro wi li < 256^8 := by
    have bound := (c.scalarResources
      (before.image.header.phoff.val+56*wi+32,rw.fileSize.val+sourceBacking true source before mode path rw relro wi li)
      (by simp [patchesWithBacking])).1
    exact bound
  have rxSize : rx.fileSize.val+requestedPoolSize before mode path < 256^8 := by
    have bound := (c.scalarResources
      (before.image.header.phoff.val+56*ri+32,rx.fileSize.val+requestedPoolSize before mode path)
      (by simp [patchesWithBacking])).1
    exact bound
  have shape := scalar_load_shape before _ rw rx wi ri
    (sourceBacking true source before mode path rw relro wi li) (requestedPoolSize before mode path)
    memory rwSize rxSize compatible
  obtain ⟨target,built,size,header,programs⟩ := construct_programs c kept
  have dynamic := GapPlacementGeometry.extent c target actual size shape
  let pool : Extent target actual :=
    ⟨rx.address.val+rx.fileSize.val,rx.offset.val+rx.fileSize.val,requestedPoolSize before mode path,
      poolNoWrap,PoolLoadMapping.mapped_pool c shape,by rw [size]; exact PoolLoadMapping.pool_fits c⟩
  exact ⟨target,built,size,header,programs,dynamic,pool,mapExtent_complete pool,rfl⟩

private def dynamicWord (n : Nat) : Word .elf64 := ⟨n % 256^8,Nat.mod_lt _ (by decide)⟩

def dynamicDesired (dyn rw : Program) (backing width : Nat) : Program :=
  { dyn with offset := dynamicWord (rw.offset.val-backing), address := dynamicWord (rw.address.val-backing), fileSize := dynamicWord width, memorySize := dynamicWord width }

private theorem dynamicDesired_fields (widthFits : width < 256^8) :
    (dynamicDesired dyn rw backing width).offset.val = rw.offset.val-backing ∧
    (dynamicDesired dyn rw backing width).address.val = rw.address.val-backing ∧
    (dynamicDesired dyn rw backing width).fileSize.val = width ∧
    (dynamicDesired dyn rw backing width).memorySize.val = width := by
  have offsetFit : rw.offset.val-backing < 256^8 := lt_of_le_of_lt (Nat.sub_le _ _) rw.offset.isLt
  have addressFit : rw.address.val-backing < 256^8 := lt_of_le_of_lt (Nat.sub_le _ _) rw.address.isLt
  simp only [dynamicDesired,dynamicWord,Nat.mod_eq_of_lt offsetFit,Nat.mod_eq_of_lt addressFit,Nat.mod_eq_of_lt widthFits,and_self]

/-- The SAME emitted descriptor selects the mapped new DYNAMIC. Prefix decoding is
left as the actual byte reader, not supplied as an applicability premise. -/
theorem construct_dynamic_reader
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (kept : keepsBytes source before.image.order
      (sourceFields true source before mode path rx rw relro ri wi li di sym got ss ps) 0 64 = true)
    (compatible : ∀ item ∈ before.image.programs.zipIdx,
      ProgramColumnsCompatible source before.image.order (before.image.header.phoff.val+item.2*56)
        (sourceFields true source before mode path rx rw relro ri wi li di sym got ss ps)
        (loadColumns true (item.1.kind.val == 1))
        (loadDesired rw rx wi ri (sourceBacking true source before mode path rw relro wi li)
          (requestedPoolSize before mode path) item))
    (dynamicCompatible : ProgramColumnsCompatible source before.image.order (before.image.header.phoff.val+di*56)
      (sourceFields true source before mode path rx rw relro ri wi li di sym got ss ps) (loadColumns true true)
      (dynamicDesired dyn rw (sourceBacking true source before mode path rw relro wi li) (requestedDynamicSize before mode path)))
    (poolNoWrap : rx.address.val+rx.fileSize.val+requestedPoolSize before mode path ≤ 2^64) :
    let actual := scalarProgramRows source before.image.order before.image.header
      (sourceFields true source before mode path rx rw relro ri wi li di sym got ss ps)
    ∃ target, constructWithReuse true source before mode path = .ok target ∧ target.size = source.size ∧
      runtimeHeader target = .ok (before.image.order,before.image.header) ∧
      readPrograms target before.image.order before.image.header = .ok actual ∧
      readDynamic target before.image.order actual =
        dynamicPrefix target before.image.order (rw.offset.val-sourceBacking true source before mode path rw relro wi li)
          (requestedDynamicSize before mode path/16) ∧
      (∃ pool : Extent target actual,
        mapExtent target actual (rx.address.val+rx.fileSize.val) (requestedPoolSize before mode path) = .ok pool ∧
        pool.offset = rx.offset.val+rx.fileSize.val) := by
  intro actual
  let assignments := sourceFields true source before mode path rx rw relro ri wi li di sym got ss ps
  let backing := sourceBacking true source before mode path rw relro wi li
  let wanted := loadDesired rw rx wi ri backing (requestedPoolSize before mode path)
  have kinds : ∀ item ∈ before.image.programs.zipIdx, (wanted item).kind = item.1.kind := fun _ _ => loadDesired_kind
  have relations := scalar_programs_load_fields before assignments wanted true kinds compatible
  obtain ⟨chosen,single,offset,address,file,memory⟩ := scalar_dynamic_selected before assignments dyn
    (dynamicDesired dyn rw backing (requestedDynamicSize before mode path)) di c.dynamicSelected
    (relations.imp (fun _ _ relation => relation.1)) dynamicCompatible
  have rwSelected := GapSourceGeometry.selected_mem (test := fun p => p.kind.val == 1 && p.flags.val == 6) c.rwSelected
  have rxSelected := GapSourceGeometry.selected_mem (test := fun p => p.kind.val == 1 && p.flags.val == 5) c.rxSelected
  have rwKind : rw.kind.val = 1 := by
    have pair : rw.kind.val = 1 ∧ rw.flags.val = 6 := by simpa using rwSelected.2
    exact pair.1
  have room := c.affine
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at room
  have rwWidth : rw.memorySize.val+backing < 256^8 :=
    (c.scalarResources (before.image.header.phoff.val+56*wi+40,rw.memorySize.val+backing) (by simp [patchesWithBacking,backing])).1
  have rxWidth : rx.fileSize.val+requestedPoolSize before mode path < 256^8 :=
    (c.scalarResources (before.image.header.phoff.val+56*ri+32,rx.fileSize.val+requestedPoolSize before mode path) (by simp [patchesWithBacking])).1
  have dynWidth : requestedDynamicSize before mode path < 256^8 :=
    (c.scalarResources (before.image.header.phoff.val+56*di+32,requestedDynamicSize before mode path) (by simp [patchesWithBacking])).1
  have numeric := loadDesired_valid before rw rx wi ri backing (requestedPoolSize before mode path) rwKind
    (List.mk_mem_zipIdx_iff_getElem?.mp rwSelected.1) (List.mk_mem_zipIdx_iff_getElem?.mp rxSelected.1)
    room.1.1.1.1.1.2 room.1.1.1.1.2 rwWidth rxWidth (PoolLoadMapping.pool_fits c) poolNoWrap
  have valid := scalar_load_valid before assignments wanted kinds compatible numeric
  obtain ⟨target,built,size,header,programs,⟨extent,mapped,extentOffset⟩,pool⟩ :=
    construct_mapped_extents c true kept compatible poolNoWrap
  have fields := dynamicDesired_fields (dyn := dyn) (rw := rw) (backing := backing) dynWidth
  have chosenOffset : chosen.offset.val = rw.offset.val-backing := (congrArg Fin.val offset).trans fields.1
  have chosenAddress : chosen.address.val = rw.address.val-backing := (congrArg Fin.val address).trans fields.2.1
  have chosenFile : chosen.fileSize.val = requestedDynamicSize before mode path := (congrArg Fin.val file).trans fields.2.2.1
  have chosenMemory : chosen.memorySize.val = requestedDynamicSize before mode path := (congrArg Fin.val memory).trans fields.2.2.2
  have selectedMap : mapExtent target actual chosen.address.val chosen.fileSize.val = .ok extent := by
    simpa only [chosenAddress,chosenFile] using mapped
  have read := DynamicRootSelection.readDynamic_selected (order := before.image.order)
    (by simpa only [size] using valid) single (by rw [chosenFile,chosenMemory]) selectedMap
    (extentOffset.trans chosenOffset.symm)
  exact ⟨target,built,size,header,programs,by simpa only [chosenOffset,chosenFile] using read,pool⟩

end ElfDenotation.GapInsertion
