import OriginalProducer
import AfterFields
import PreparedSource
open Patchelf Elf ClassView Fields
open Patchelf.Research.Growth
namespace Patchelf.Research.FieldFusion
private theorem binds {α β : Type} (value : α) (k : α → Except String β) :
    (Except.ok value >>= k)=k value := rfl
private theorem oneOriginalLoad (x : Nat) (success : Nat → α) (failure : Array Nat → α) :
    originalInsert.match_18 (fun _ => α) #[x] success failure=success x := rfl
set_option maxHeartbeats 3000000 in
theorem original_eq (o : Origins) (b text : ByteArray) (refs : Array (Nat × ByteArray)) (page : Nat)
    (h : SourceLayout o b text refs page) :
    originalInsert b text 15 false none page false true none false false true =
      insertDynamicString b text 15 false none page false true none false false true := by
  obtain ⟨s⟩ := stages o b text refs page h
  unfold originalInsert
  simp (config := {iota := false}) only [original_room_eq,original_transport_eq]
  unfold insertDynamicString prepareInsertion
  simp (config := {iota := false}) only [h.header,binds,h.dynamic,h.strings,h.poolOrdinal,h.roles]
  have room := s.roomRecorded
  have oldRoom := s.roomWritten
  have hs := s.fieldsRecorded
  have hd := s.dynamicRecorded
  have arch : o.v.format.wide=false := h.class_
  have machine : o.v.format.field b o.v.format.header 0 .machine=8 := h.machine
  have good (msg : String) : need true msg=.ok () := rfl
  simp (config := {iota := false}) only [Bool.false_eq_true,ite_false,ite_true,Option.isSome_none,
    Bool.true_and,Bool.false_and,Bool.and_false,Bool.and_true,Bool.true_or,Bool.or_true,
    Bool.or_false,Bool.not_false,Bool.not_true,beq_self_eq_true,arch,machine,h.cache,h.textNonempty,h.mapped,
    good,pure_bind,binds,h.pool,h.dynOrdinal]
  have declared := h.declared
  have owned := h.owner
  dsimp only [Origins.loads,Origins.prog,Origins.f] at declared owned
  simp (config := {iota := false}) only [declared,good,binds]
  dsimp only
  conv =>
    lhs
    pattern (Array.filterMap _ o.v.segments.zipIdx)
    tactic => exact owned
  conv =>
    rhs
    pattern (Array.filterMap _ o.v.segments.zipIdx)
    tactic => exact owned
  simp (config := {iota := false}) only [oneLoad,oneOriginalLoad]
  have permission := h.permissions
  have cutoff := h.cut
  have aligned := h.alignment
  have fits := h.width
  have bss := h.bss
  dsimp only [Origins.prog,Origins.owner,Origins.virt,Origins.cut,Origins.align,Origins.area,Origins.va,Origins.move,Origins.f] at permission cutoff aligned fits room oldRoom bss
  simp (config := {iota := false}) only [permission,decide_eq_true cutoff.1,decide_eq_true cutoff.2,
    Bool.and_self,beq_iff_eq.mpr aligned,decide_eq_true fits,good,binds,room,oldRoom,bss,Bool.not_false]
  conv =>
    lhs
    pattern (forIn [:o.v.segments.size] _ _)
    tactic => exact loads_clear o b text (max 1 page) h.loads
  conv =>
    rhs
    pattern (forIn [:o.v.segments.size] _ _)
    tactic => exact loads_clear o b text (max 1 page) h.loads
  have protection := h.protection
  have path := h.path
  have tab := h.tab
  have size := h.size
  have pointer := h.poolAddress
  have length := h.poolSize
  dsimp only [Origins.prog,Origins.owner,Origins.virt,Origins.cut,Origins.align,Origins.area,Origins.move,Origins.ids,
    Origins.row,Origins.base,Origins.f] at protection path tab size pointer length hs hd
  have sameOr (x y : Bool) : (x || (x || y))=(x || y) := by cases x <;> rfl
  simp (config := {iota := false}) only [binds,beq_iff_eq.mpr protection,good,Option.all_none,Bool.and_true,
    sameOr,path,tab,size,pointer,length,beq_self_eq_true]
  conv in (movedFields _ _ _ _ _ _ _ _ _) => tactic => exact hs
  simp (config := {iota := false}) only [binds]
  conv in (dynamicFields _ _ _ _ _ _ _ _ _ _ _ _) => tactic => exact hd
  simp (config := {iota := false}) only [binds]
  have oldMove (k : ByteArray → Except String ByteArray) := after_moved o.v b s.roomBytes s.fieldBytes
    #[o.move b text] o.ds none o.load (o.owner b .fileSize+(o.area b text).len) k s.fieldsWritten
  dsimp only [Origins.prog,Origins.owner,Origins.virt,Origins.cut,Origins.align,Origins.area,Origins.move,Origins.f] at oldMove
  simp only [pure_bind] at oldMove ⊢
  refine (oldMove _).trans ?_
  have oldDynamic (k : ByteArray → Except String ByteArray) := after_dynamic o.v b s.fieldBytes s.writtenBytes
    #[o.move b text] (o.base o.tableRow) (o.base o.sizeRow) (o.base o.pathRow)
    (o.move b text).addr (o.move b text).payload.size 15 o.pool.file.len k s.dynamicWritten
  dsimp only [Origins.prog,Origins.owner,Origins.virt,Origins.cut,Origins.align,Origins.area,Origins.move,Origins.base,Origins.f] at oldDynamic
  refine (oldDynamic _).trans ?_
  simp only [Insertion.run,PlacementImage.emit,s.replay,binds]
  simp only [Array.forIn_pure_yield_eq_foldl]
  by_cases zero : advance o.v b (o.area b text) (max 1 page)=0
  · dsimp only [Origins.area,Origins.move,Origins.owner,Origins.prog,Origins.align,Origins.f,Origins.cut,Origins.virt] at zero
    simp only [zero]
    rfl
  · have neq : (advance o.v b (o.area b text) (max 1 page) != 0)=true := by simpa using zero
    have eqf : (advance o.v b (o.area b text) (max 1 page) == 0)=false := by simpa using zero
    dsimp only [Origins.area,Origins.move,Origins.owner,Origins.prog,Origins.align,Origins.f,Origins.cut,Origins.virt] at neq eqf
    simp only [neq,eqf]
    rfl

end Patchelf.Research.FieldFusion
