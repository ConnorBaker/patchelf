import Stages
open Patchelf Elf ClassView
namespace Patchelf.Research.FieldFusion

theorem after_moved (v : View) (input target out : ByteArray) (moves : Array Move) (ds : Nat)
    (interpPh : Option Nat) (load loadSize : Nat) (k : ByteArray → Except String α)
    (written : movedFields v input target moves ds interpPh load loadSize v.format.put = .ok out) :
    (do
      let f := v.format
      let prog := fun i => f.field input f.program (v.phBase i)
      let mut target := target
      for m in moves do
        for (slot,value) in [(Slot.offset,m.file.pos),(.address,m.addr),(.fileSize,m.file.len)] do
          target ← f.put target f.sectionTable (v.shBase m.index) slot value
        if m.index != ds then
          let some pi := interpPh | throw "missing interpreter owner"
          for (slot,value) in [(Slot.offset,m.file.pos),(.address,m.addr),(.physicalAddress,if prog pi .physicalAddress == 0 then 0 else m.addr),
                              (.fileSize,m.file.len),(.memorySize,m.file.len)] do
            target ← f.put target f.program (v.phBase pi) slot value
      for slot in [Slot.fileSize,.memorySize] do target ← f.put target f.program (v.phBase load) slot loadSize
      k target) = k out := by
  cases interpPh <;> {
    have h := congrArg (fun x => x >>= k) written
    simpa only [movedFields,bind_assoc,pure_bind] using h
  }

theorem after_dynamic (v : View) (input target out : ByteArray) (moves : Array Move)
    (tab sz path addr size tag index : Nat) (k : ByteArray → Except String α)
    (written : dynamicFields v input target moves tab sz path addr size tag index v.format.put = .ok out) :
    (do
      let f := v.format
      let a ← f.put target f.dynamic tab .value addr
      let b ← f.put a f.dynamic sz .value size
      let c ← f.put b f.dynamic path .tag tag
      let d ← f.put c f.dynamic path .value index
      let out ← transportOwners v input d moves
      k out) = k out := by
  have h := congrArg (fun x => x >>= k) written
  simpa only [dynamicFields,bind_assoc,pure_bind] using h

end Patchelf.Research.FieldFusion
