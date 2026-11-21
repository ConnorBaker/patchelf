import SelectedReference
import Stages
open Patchelf Elf ClassView
namespace Patchelf.Research.FieldFusion
private theorem oneArray [Monad m] [LawfulMonad m] (x : α) (b : β) (f : α → β → m (ForInStep β)) :
    forIn #[x] b f = (do match ← f x b with | .done r => pure r | .yield r => pure r) := by
  rw [← Array.forIn_toList]
  rfl
private theorem yieldOne (x : α) (b : β) (f : α → β → Except String β) :
    forIn #[x] b (fun a b => do let c ← f a b; pure (.yield c))=f x b := by
  rw [oneArray]
  cases h : f x b <;> rfl

theorem selected_moved (v : View) (input target : ByteArray) (m : Move) (ds load loadSize : Nat)
    (owner : m.index=ds) :
    movedFields v input target #[m] ds none load loadSize v.format.put =
    (do let out ← SelectedReference.writeMove v input target m none
        let mut out := out
        for slot in [Slot.fileSize,.memorySize] do
          out ← v.format.put out v.format.program (v.phBase load) slot loadSize
        return out) := by
  unfold movedFields
  have loop : forIn #[m] target (fun m out => do
      let out ← SelectedReference.writeMove v input out m none
      pure (.yield out)) = SelectedReference.writeMove v input target m none := yieldOne m target _
  simp only [SelectedReference.writeMove] at loop
  simp only [oneArray]
  simp only [owner,bne_self_eq_false,Bool.false_eq_true,ite_false]
  cases h : (forIn [(Slot.offset, m.file.pos), (Slot.address, m.addr), (Slot.fileSize, m.file.len)] target
    (fun (a : Slot × Nat) (out : ByteArray) => (do
      let out ← v.format.put out v.format.sectionTable (v.shBase ds) a.1 a.2
      pure (.yield out) : Except String (ForInStep ByteArray)))) <;> simp_all [SelectedReference.writeMove,bind_assoc]
theorem after_selected_moved (v : View) (input target out : ByteArray) (m : Move) (ds load loadSize : Nat)
    (owner : m.index=ds) (k : ByteArray → Except String α)
    (written : movedFields v input target #[m] ds none load loadSize v.format.put=.ok out) :
    (do
      let mut target := target
      for move in #[m] do
        target ← SelectedReference.writeMove v input target move (if move.index==ds then none else none)
      for slot in [Slot.fileSize,.memorySize] do
        target ← v.format.put target v.format.program (v.phBase load) slot loadSize
      k target) = k out := by
  have flat := (selected_moved v input target m ds load loadSize owner).symm.trans written
  have loop : forIn #[m] target (fun move target => do
      let out ← SelectedReference.writeMove v input target move (if move.index==ds then none else none)
      pure (.yield out))=SelectedReference.writeMove v input target m none := by
    simp only [ite_self]
    exact yieldOne m target _
  have final := congrArg (fun x => x >>= k) flat
  simpa only [loop,bind_assoc,pure_bind] using final
theorem selected_install (base : ByteArray) (cut advance : Nat) (moves : Array Move) :
    SelectedReference.installMoves base cut advance moves =
      moves.foldl (fun out m => m.payload.copySlice 0 out m.file.pos m.file.len)
        (if advance != 0 then base.extract 0 cut ++ ByteArray.mk (Array.replicate advance 0) ++ base.extract cut base.size else base) := by
  unfold SelectedReference.installMoves
  simp only [Id.run]
  split <;> simp only [pure_bind,Array.forIn_pure_yield_eq_foldl,bind_pure] <;> rfl
end Patchelf.Research.FieldFusion
