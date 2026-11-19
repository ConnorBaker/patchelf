import PageWindowResources
import TypedProtectionRows
namespace ElfDenotation.PageWindowResources
open Growth Growth.FormatSpec NameOnly.RuntimeCore SharedDocument GapInsertion GapLoadGeometry GapLoadDesired GlibcPHTObserver

private theorem desired_flags : (loadDesired rw rx wi ri backing poolSize item).flags = item.1.flags := by
  unfold loadDesired
  split
  · split
    · rfl
    · split <;> rfl
  · rfl

private theorem row_transport (h : HeaderValues .elf64) (fileSize page address : Nat)
    (s : LoadShape rw rx wi ri backing poolSize item t) (flags : t.flags = item.1.flags)
    (rwSize : rw.fileSize.val+backing < 256^8) (rxSize : rx.fileSize.val+poolSize < 256^8) :
    row h fileSize page address (loadDesired rw rx wi ri backing poolSize item) = row h fileSize page address t := by
  by_cases load : item.1.kind.val = 1
  · obtain ⟨a,o,f⟩ := s.2 load
    obtain ⟨da,d_o,df⟩ := loadDesired_mapping_fields (wi := wi) (ri := ri) load rwSize rxSize
    simp only [row,isRX,loadFits,covers,linkAddress,mapStart,mapEnd,mapOff,loadDesired_kind,s.1,
      desired_flags,flags,da,d_o,df,a,o,f]
  · have absent : (item.1.kind.val == 1) = false := by simpa only [beq_eq_false_iff_ne] using load
    simp [row,isRX,loadFits,covers,loadDesired_kind,s.1,bne,absent]

/-- Numeric page conditions on the source program list after affine LOAD field changes. -/
def planned (h : HeaderValues .elf64) (fileSize page address : Nat)
    (rw rx : Program) (wi ri backing poolSize : Nat) (programs : List Program) : Bool :=
  resources h fileSize page address
    (programs.zipIdx.map fun x => row h fileSize page address (loadDesired rw rx wi ri backing poolSize x))

/-- Exactly the ELF header fields consulted by the registered PHT observer. -/
structure HeaderAgreement (x y : HeaderValues .elf64) : Prop where
  kind : x.kind = y.kind
  machine : x.machine = y.machine
  entrySize : x.phentsize = y.phentsize
  count : x.phnum = y.phnum
  offset : x.phoff = y.phoff

theorem HeaderAgreement.refl (h : HeaderValues .elf64) : HeaderAgreement h h := ⟨rfl,rfl,rfl,rfl,rfl⟩

private theorem resources_header (same : HeaderAgreement x y) (programs : List Program) :
    resources x size page address (programs.map (row x size page address)) =
    resources y size page address (programs.map (row y size page address)) := by
  have rows : row x size page address = row y size page address := by
    funext p
    simp only [row,same.count,same.offset]
  simp only [resources,rows,same.kind,same.machine,same.entrySize,same.count,same.offset]

theorem action_target_pageView
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (action : GapProgramAction.rows rx rw relro ri wi li di (requestedPoolSize before mode path)
      (requestedDynamicSize before mode path) (sourceBacking true source before mode path rw relro wi li)
      before.image.programs = .ok programs)
    (poolNoWrap : rx.address.val+rx.fileSize.val+requestedPoolSize before mode path ≤ 2^64)
    (new : planned before.image.header source.size page address rw rx wi ri
      (sourceBacking true source before mode path rw relro wi li) (requestedPoolSize before mode path)
      before.image.programs = true)
    (out : Buffer) (im : Image) (hdr : HeaderAgreement im.header before.image.header) (ph : im.programs = programs)
    (size : out.size = source.size) :
    ∃ newRX, InsertionViews.pageView out im page im.programs.length = .ok (address,newRX,true) := by
  apply observe_of_resources
  rw [resources_header hdr,ph,size]
  let backing := sourceBacking true source before mode path rw relro wi li
  let poolSize := requestedPoolSize before mode path
  have rF : rw.fileSize.val+backing < 256^8 :=
    (c.scalarResources (before.image.header.phoff.val+56*wi+32,_) (by simp [patchesWithBacking,backing])).1
  have xF : rx.fileSize.val+poolSize < 256^8 :=
    (c.scalarResources (before.image.header.phoff.val+56*ri+32,_) (by simp [patchesWithBacking,poolSize])).1
  have shapes := (GapProgramAction.action_geometry c action poolNoWrap).1
  have computed := List.mapM_eq_ok_iff_forall₂.mp action
  unfold planned at new
  convert new using 2
  apply List.ext_getElem
  · simpa only [List.length_map] using shapes.length_eq.symm
  · intro i hi hj
    simp only [List.getElem_map]
    simp only [List.length_map] at hi hj
    exact (row_transport _ _ _ _ (shapes.get hj hi) (GapProgramAction.row_permissions (computed.get hj hi)).2 rF xF).symm
end ElfDenotation.PageWindowResources
