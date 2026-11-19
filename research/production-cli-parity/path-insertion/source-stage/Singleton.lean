import SourceStage
namespace Patchelf.Research.SourceStage
open Elf ClassView
/-- The actual ordinary move loop has one pool move and no interpreter owner. -/
theorem single_move (v : View) (src : ByteArray) (ds off addr size : Nat)
    (pool : ClassView.Section) (payload : ByteArray) :
    (do
      let mut target := src
      for m in (#[].push (⟨ds,pool,⟨off,size⟩,addr,payload⟩ : Move)) do
        for (slot,value) in [(Slot.offset,m.file.pos),(.address,m.addr),(.fileSize,m.file.len)] do
          target ← v.format.put target v.format.sectionTable (v.shBase m.index) slot value
        if m.index != ds then
          let some _pi := (none : Option Nat) | throw "missing interpreter owner"
      return target : Except String ByteArray) =
    (do
      let mut target := src
      for (slot,value) in [(Slot.offset,off),(.address,addr),(.fileSize,size)] do
        target ← v.format.put target v.format.sectionTable (v.shBase ds) slot value
      return target : Except String ByteArray) := by
  simp only [←Array.forIn_toList,Array.toList_push,List.nil_append,List.forIn_cons,List.forIn_nil]
  cases first : v.format.put src v.format.sectionTable (v.shBase ds) .offset off with
  | error e => rfl
  | ok b =>
    dsimp only [bind,Except.bind,pure,Except.pure]
    cases second : v.format.put b v.format.sectionTable (v.shBase ds) .address addr with
    | error e => rfl
    | ok c =>
      dsimp only [bind,Except.bind,pure,Except.pure]
      cases third : v.format.put c v.format.sectionTable (v.shBase ds) .fileSize size <;>
        simp [bne_self_eq_false]

theorem single_copy (src : ByteArray) (m : Move) :
    forIn (#[].push m) src (fun m b => pure (.yield (m.payload.copySlice 0 b m.file.pos m.file.len)) :
      Move → ByteArray → Except String (ForInStep ByteArray)) =
      .ok (m.payload.copySlice 0 src m.file.pos m.file.len) := by
  rw [←Array.forIn_toList]
  rfl
