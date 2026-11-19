import SourceDynamicExtents
import SourceProtection
namespace ElfDenotation.GapInsertion
open Growth Growth.FormatSpec NameOnly.RuntimeCore SharedLoadGeometry GapLoadDesired
open WholeRootIntegration.ColumnFrame Std.WP Lean.Order

/-- A successful actual mapper and an elected contributor determine the same
unique complete LOAD selector used by InsertionContext.observe. -/
theorem mapped_unique_owner {programs : List Program} (mapped : mapped (segments programs) address width = .ok offset)
    (member : owner ∈ programs) (hit : candidate address width owner = true) :
    programs.filter (candidate address width) = [owner] := by
  have selected := List.mem_filter.mpr ⟨member,hit⟩
  rw [mapped_offsets] at mapped
  unfold mappingOffsets at mapped
  generalize eq : programs.filter (candidate address width) = rows at mapped selected ⊢
  cases rows with
  | nil => cases selected
  | cons row rows =>
    cases rows with
    | nil => exact congrArg List.singleton (List.mem_singleton.mp selected).symm
    | cons next rest => cases mapped

/-- Flags are a separate consumed column, absent from the mapping-only mask. -/
theorem scalar_flags_at (before : DirectBoundary.Boundary source) (assignments : List (Nat×Nat))
    (atSource : before.image.programs[index]? = some old)
    (compatible : ProgramColumnsCompatible source before.image.order
      (before.image.header.phoff.val+index*56) assignments (fun column => column != 1) old) :
    ∃ actual, (scalarProgramRows source before.image.order before.image.header assignments)[index]? = some actual ∧
      actual.flags = old.flags := by
  have bound := (List.getElem?_eq_some_iff.mp atSource).1
  have count := source_program_count before
  have fields := scalar_program_fields source before.image.order before.image.header assignments index
    (by omega) (fun column => column != 1) old compatible
  have flag := fields.2.1 (by decide)
  refine ⟨_,List.getElem?_eq_some_iff.mpr ⟨?_,rfl⟩,flag.symm⟩
  simpa only [scalarProgramRows,List.length_map,List.length_range,count] using bound

private theorem indexed_related {R : (α×Nat) → β → Prop} {xs : List α} {ys : List β}
    (related : List.Forall₂ R xs.zipIdx ys) (oldAt : xs[index]? = some old)
    (freshAt : ys[index]? = some fresh) : R (old,index) fresh := by
  obtain ⟨oldBound,oldEq⟩ := List.getElem?_eq_some_iff.mp oldAt
  obtain ⟨freshBound,freshEq⟩ := List.getElem?_eq_some_iff.mp freshAt
  have rel := (List.forall₂_iff_get.mp related).2 index (by simpa using oldBound) freshBound
  simpa only [List.get_eq_getElem,List.getElem_zipIdx,Nat.zero_add,oldEq,freshEq] using rel

def PresealWritableOwner (programs : List Program) (address width offset : Nat) : Prop :=
  ∃ owner, programs.filter (fun p => p.kind.val == 1 && p.address.val ≤ address &&
      address+width ≤ p.address.val+p.fileSize.val) = [owner] ∧
    owner.flags.val.testBit 1 = true ∧ address+width ≤ owner.address.val+owner.memorySize.val ∧
    owner.offset.val+(address-owner.address.val) = offset

/-- Source-qualified pre-seal ownership of the actual scalar-emitted PHT.
The source-evaluable flag-column condition is additional to the existing LOAD
coordinate/memory conditions; no output selector or permission success is assumed. -/
theorem scalar_preseal_owner
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (compatible : ∀ item ∈ before.image.programs.zipIdx,
      ProgramColumnsCompatible source before.image.order (before.image.header.phoff.val+item.2*56)
        (sourceFields true source before mode path rx rw relro ri wi li di sym got ss ps)
        (loadColumns true (item.1.kind.val == 1))
        (loadDesired rw rx wi ri (sourceBacking true source before mode path rw relro wi li)
          (requestedPoolSize before mode path) item))
    (flags : ProgramColumnsCompatible source before.image.order (before.image.header.phoff.val+wi*56)
      (sourceFields true source before mode path rx rw relro ri wi li di sym got ss ps)
      (fun column => column != 1) rw) :
    let actual := scalarProgramRows source before.image.order before.image.header
      (sourceFields true source before mode path rx rw relro ri wi li di sym got ss ps)
    let address := rw.address.val-sourceBacking true source before mode path rw relro wi li
    let width := requestedDynamicSize before mode path
    PresealWritableOwner actual address width
      (rw.offset.val-sourceBacking true source before mode path rw relro wi li) := by
  intro actual address width
  let backing := sourceBacking true source before mode path rw relro wi li
  let assignments := sourceFields true source before mode path rx rw relro ri wi li di sym got ss ps
  have selected := GapSourceGeometry.selected_mem (test := fun p => p.kind.val == 1 && p.flags.val == 6) c.rwSelected
  have sourceAt := List.mk_mem_zipIdx_iff_getElem?.mp selected.1
  have kinds : rw.kind.val = 1 ∧ rw.flags.val = 6 := by simpa using selected.2
  have rwSize : rw.fileSize.val+backing < 256^8 :=
    (c.scalarResources (before.image.header.phoff.val+56*wi+32,rw.fileSize.val+backing)
      (by simp [patchesWithBacking,backing])).1
  have rwMemory : rw.memorySize.val+backing < 256^8 :=
    (c.scalarResources (before.image.header.phoff.val+56*wi+40,rw.memorySize.val+backing)
      (by simp [patchesWithBacking,backing])).1
  have rxSize : rx.fileSize.val+requestedPoolSize before mode path < 256^8 :=
    (c.scalarResources (before.image.header.phoff.val+56*ri+32,rx.fileSize.val+requestedPoolSize before mode path)
      (by simp [patchesWithBacking])).1
  have fields := scalar_programs_load_fields before assignments
    (loadDesired rw rx wi ri backing (requestedPoolSize before mode path)) true (fun _ _ => loadDesired_kind) compatible
  obtain ⟨owner,ownerAt,ownerFlags⟩ := scalar_flags_at before assignments sourceAt flags
  have rowFields := indexed_related fields sourceAt ownerAt
  obtain ⟨addr,off,file,memory⟩ := rowFields.2 kinds.1
  have desired := loadDesired_mapping_fields (item := (rw,wi)) (wi := wi) (ri := ri) kinds.1 rwSize rxSize
  have desiredMemory := loadDesired_memory_field (item := (rw,wi)) (wi := wi) (ri := ri) kinds.1 rwMemory rxSize
  simp only [↓reduceIte] at desired desiredMemory
  have ownerAddress : owner.address.val = address := (congrArg Fin.val addr).trans desired.1
  have ownerOffset : owner.offset.val = rw.offset.val-backing := (congrArg Fin.val off).trans desired.2.1
  have ownerFile : owner.fileSize.val = rw.fileSize.val+backing := (congrArg Fin.val file).trans desired.2.2
  have ownerMemory : owner.memorySize.val = rw.memorySize.val+backing := (congrArg Fin.val (memory rfl)).trans desiredMemory
  have covered := GapPlacementGeometry.covered (source := source) (before := before) (mode := mode) (path := path)
    (rw := rw) (relro := relro) (wi := wi) (li := li)
  change width ≤ rw.fileSize.val+backing at covered
  have fits := GapSourceGeometry.source_load_sizes before rw (List.fst_mem_of_mem_zipIdx selected.1) kinds.1
  have hit : candidate address width owner = true := by
    simp only [candidate,rowFields.1,kinds.1,beq_self_eq_true,Bool.true_and,ownerAddress,ownerFile]
    change decide (address ≤ address) && decide (address+width ≤ address+(rw.fileSize.val+backing)) = true
    simp only [decide_eq_true_eq,Bool.and_eq_true]; exact ⟨Nat.le_refl _,Nat.add_le_add_left covered address⟩
  have shape := scalar_load_shape before assignments rw rx wi ri backing (requestedPoolSize before mode path) true rwSize rxSize compatible
  have mapped := GapPlacementGeometry.mapping c actual shape
  refine ⟨owner,mapped_unique_owner mapped (List.mem_of_getElem? ownerAt) hit,?_,?_,?_⟩
  · rw [ownerFlags,kinds.2]; decide
  · omega
  · rw [ownerOffset,ownerAddress]; simp [address,backing]
theorem construct_preseal_owner
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (compatible : ∀ item ∈ before.image.programs.zipIdx,
      ProgramColumnsCompatible source before.image.order (before.image.header.phoff.val+item.2*56)
        (sourceFields true source before mode path rx rw relro ri wi li di sym got ss ps)
        (loadColumns true (item.1.kind.val == 1))
        (loadDesired rw rx wi ri (sourceBacking true source before mode path rw relro wi li)
          (requestedPoolSize before mode path) item))
    (flags : ProgramColumnsCompatible source before.image.order (before.image.header.phoff.val+wi*56)
      (sourceFields true source before mode path rx rw relro ri wi li di sym got ss ps)
      (fun column => column != 1) rw)
    (kept : keepsBytes source before.image.order
      (sourceFields true source before mode path rx rw relro ri wi li di sym got ss ps) 0 64 = true) :
    ∃ target, constructWithReuse true source before mode path = .ok target ∧ target.size = source.size ∧
      runtimeHeader target = .ok (before.image.order,before.image.header) ∧
      ∃ programs, readPrograms target before.image.order before.image.header = .ok programs ∧
        PresealWritableOwner programs
          (rw.address.val-sourceBacking true source before mode path rw relro wi li)
          (requestedDynamicSize before mode path)
          (rw.offset.val-sourceBacking true source before mode path rw relro wi li) := by
  obtain ⟨target,built,size,header,programs⟩ := construct_programs c kept
  exact ⟨target,built,size,header,_,programs,scalar_preseal_owner c compatible flags⟩

/-- Source permission is elected by the actual existing contextual interpretation. -/
theorem source_dynamic_writable
    (observed : InsertionContext.observe source before watch = .ok context) :
    before.image.layout.program.flags.val.testBit 1 = true := by
  obtain ⟨_,_,writeBit,_⟩ := PageRehome.source_protection observed
  exact writeBit

theorem source_selected_dynamic_writable
    (selected : before.image.programs.zipIdx.filter (fun p => p.1.kind.val == 2) = [(dyn,di)])
    (observed : InsertionContext.observe source before watch = .ok context) :
    dyn.flags.val.testBit 1 = true := by
  have selectedMem := GapSourceGeometry.selected_mem (test := fun p => p.kind.val == 2) selected
  have member : dyn ∈ before.image.programs.filter (fun p => p.kind.val == 2) :=
    List.mem_filter.mpr ⟨List.fst_mem_of_mem_zipIdx selectedMem.1,selectedMem.2⟩
  rw [before.image.layout.programSelected] at member
  have same := List.mem_singleton.mp member
  rw [same]
  exact source_dynamic_writable observed

/-- The actual selected emitted DYNAMIC retains its source-derived permission,
using a flag-column source condition separate from the coordinate mask. -/
theorem scalar_dynamic_writable (before : DirectBoundary.Boundary source)
    (assignments : List (Nat×Nat)) (dyn wanted : Program) (di : Nat)
    (selected : before.image.programs.zipIdx.filter (fun p => p.1.kind.val == 2) = [(dyn,di)])
    (kinds : List.Forall₂ (fun item actual => actual.kind = item.1.kind)
      before.image.programs.zipIdx (scalarProgramRows source before.image.order before.image.header assignments))
    (compatible : ProgramColumnsCompatible source before.image.order (before.image.header.phoff.val+di*56)
      assignments (loadColumns true true) wanted)
    (flags : ProgramColumnsCompatible source before.image.order (before.image.header.phoff.val+di*56)
      assignments (fun column => column != 1) dyn)
    (writable : dyn.flags.val.testBit 1 = true) :
    ∃ chosen, (scalarProgramRows source before.image.order before.image.header assignments).filter
      (fun p => p.kind.val == 2) = [chosen] ∧ chosen.flags.val.testBit 1 = true := by
  have member := GapSourceGeometry.selected_mem (test := fun p => p.kind.val == 2) selected
  have sourceAt := List.mk_mem_zipIdx_iff_getElem?.mp member.1
  obtain ⟨actual,actualAt,flagsEq⟩ := scalar_flags_at before assignments sourceAt flags
  have kindEq := indexed_related kinds sourceAt actualAt
  obtain ⟨chosen,single,_⟩ := scalar_dynamic_selected before assignments dyn wanted di selected kinds compatible
  have actualMember : actual ∈ (scalarProgramRows source before.image.order before.image.header assignments).filter (fun p => p.kind.val == 2) := List.mem_filter.mpr ⟨List.mem_of_getElem? actualAt,by simpa only [kindEq] using member.2⟩
  rw [single] at actualMember
  have same := List.mem_singleton.mp actualMember
  refine ⟨chosen,single,?_⟩
  rw [← same,flagsEq]
  exact writable
end ElfDenotation.GapInsertion
