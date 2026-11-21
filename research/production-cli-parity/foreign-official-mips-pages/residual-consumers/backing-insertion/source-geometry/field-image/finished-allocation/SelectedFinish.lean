import SourceLayout
import FinishMeaning
import OneLoad
import Collisions
open Patchelf Elf ClassView Fields
namespace Patchelf.Research.Growth
private theorem binds {α β : Type} (value : α) (k : α → Except String β) :
    (Except.ok value >>= k)=k value := rfl
set_option maxHeartbeats 3000000 in
theorem preparedFinish (o : Origins) (b text : ByteArray) (refs : Array (Nat × ByteArray)) (page : Nat)
    (h : SourceLayout o b text refs page) :
    ∃ w finish, prepareInsertion b text 15 false none page false true none false false true=
      .ok (.placed ⟨o.f,b,b,w,o.cut b,advance o.v b (o.area b text) (max 1 page),#[o.move b text]⟩ finish) ∧
      RecordOK b.size w ∧ Finishes o b text refs finish := by
  obtain ⟨origins,room,legal⟩ := room_recorded o.v b (o.area b text) (max 1 page) h.fileRoom
  obtain ⟨fields,hs,valid⟩ := moved o.v b (o.move b text) o.load _ h.moved origins legal
  obtain ⟨writes,hd,witness⟩ := dynamic o.v b (o.move b text) fields valid h.symbols h.rows
  refine ⟨writes,?_⟩
  unfold prepareInsertion
  simp (config := {iota := false}) only [h.header,binds,h.dynamic,h.strings,h.poolOrdinal,h.roles]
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
  conv in (Array.filterMap _ o.v.segments.zipIdx) =>
    tactic => exact owned
  simp (config := {iota := false}) only [oneLoad]
  have permission := h.permissions
  have cutoff := h.cut
  have aligned := h.alignment
  have fits := h.width
  have bss := h.bss
  dsimp only [Origins.prog,Origins.owner,Origins.virt,Origins.cut,Origins.align,Origins.area,Origins.va,Origins.move,Origins.f] at permission cutoff aligned fits room bss
  simp (config := {iota := false}) only [permission,decide_eq_true cutoff.1,decide_eq_true cutoff.2,
    Bool.and_self,beq_iff_eq.mpr aligned,decide_eq_true fits,good,binds,room,bss,Bool.not_false]
  conv in (forIn [:o.v.segments.size] _ _) =>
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
  refine ⟨_,rfl,witness,?_⟩
  intro w out parsed fixup named spelling mapped payloads
  dsimp only
  simp (config := {iota := false}) only [parsed,fixup,named,mapped,binds]
  conv in (requestedCString out _ text) => tactic => exact spelling
  simp (config := {iota := false}) only [binds]
  have same : (changed refs (visibleText text) == changed refs (visibleText text))=true := beq_self_eq_true _
  dsimp only [changed] at same
  simp (config := {iota := false}) only [changed,same,Bool.and_self,good,binds]
  conv in (forIn [:o.v.segments.size] _ _) => tactic => exact opaqueBytes o.v w b out payloads
  rfl
end Patchelf.Research.Growth
#print axioms Patchelf.Research.Growth.preparedFinish
