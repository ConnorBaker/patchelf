import FieldList
import OwnerWrites
import Patchelf.Elf.BootstrapPrefix
open Patchelf Elf ClassView StoredNeeded PoolAppend Patchelf.Research.Growth
namespace EarlierRoot

def dynamicFields (m : Move) (paddr : Nat) : Fields :=
  [(.offset,m.file.pos),(.address,m.addr),(.physicalAddress,if paddr == 0 then 0 else m.addr),
   (.fileSize,m.file.len),(.memorySize,m.file.len)]

def loadKeys := [Slot.offset,.address,.physicalAddress,.fileSize,.memorySize]

structure Placement where
  v : View
  dyn : Move
  pool : Move
  prog : Nat
  load : Nat
  delta : Nat

variable (p : Placement) (src : ByteArray)

def Placement.ph (i : Nat) := p.v.format.field src p.v.format.program (p.v.phBase i)
def Placement.dynamicProgram := slots p.v.format.program (p.v.phBase p.prog)
  (dynamicFields p.dyn (p.ph src p.prog .physicalAddress))
def Placement.loadProgram := slots p.v.format.program (p.v.phBase p.load)
  (loadKeys.map fun k => (k,BootstrapPrefix.prefixField (p.ph src p.load) p.dyn.file.pos p.dyn.addr p.delta k))
def Placement.fields := moveSlots p.v p.dyn ++ p.dynamicProgram src ++ moveSlots p.v p.pool ++ p.loadProgram src
def Placement.payloads : Words := [(p.pool.file,p.pool.payload),(p.dyn.file,p.dyn.payload)]
def Placement.words (owners : Words) := p.payloads ++ owners ++ schedule p.v.format 0 0 (p.fields src)

def Placement.metadata : Except String ByteArray := do
  let first ← writeMove p.v src (← writeMove p.v src src p.dyn (some p.prog)) p.pool none
  let b ← BootstrapPrefix.writeLoad p.v.format (p.v.phBase p.load) first (p.ph src p.load)
    p.dyn.file.pos p.dyn.addr p.delta
  transportOwners p.v src b #[p.dyn,p.pool]

private theorem move0 (v : View) (src b : ByteArray) (m : Move)
    (fit : FitsAll (moveSlots v m) b.size) :
    writeMove v src b m none = .ok (emit b (schedule v.format 0 0 (moveSlots v m))) := by
  have h := put_slots v.format v.format.sectionTable (v.shBase m.index) _ b fit
  unfold writeMove
  change (do let out ← putSlots _ _ _ _ b; pure out) = _
  rw [h];rfl

private theorem move1 (fit : FitsAll (moveSlots p.v p.dyn) src.size)
    (prog : FitsAll (p.dynamicProgram src) src.size) :
    writeMove p.v src src p.dyn (some p.prog) = .ok (emit (emit src (schedule p.v.format 0 0 (moveSlots p.v p.dyn)))
      (schedule p.v.format 0 0 (p.dynamicProgram src))) := by
  have first := put_slots p.v.format p.v.format.sectionTable _ _ src fit
  let b := emit src (schedule p.v.format 0 0 (moveSlots p.v p.dyn))
  have second := put_slots p.v.format p.v.format.program _ _ b (by simpa only [emit_size,b] using prog)
  unfold writeMove
  change (do let out ← putSlots _ _ _ _ src; let next ← putSlots _ _ _ _ out; pure next)=_
  rw [first]
  change (do let next ← putSlots _ _ _ _ b; pure next)=_
  simp only [dynamicFields,Placement.ph] at second
  simpa only [bind_pure] using second

private theorem load (b : ByteArray) (fit : FitsAll (p.loadProgram src) b.size) :
    BootstrapPrefix.writeLoad p.v.format (p.v.phBase p.load) b (p.ph src p.load) p.dyn.file.pos p.dyn.addr p.delta =
      .ok (emit b (schedule p.v.format 0 0 (p.loadProgram src))) := by
  have h := put_slots p.v.format p.v.format.program _ _ b fit
  change putSlots _ _ _ _ b = .ok (emit b (schedule p.v.format 0 0 (p.loadProgram src))) at h
  rw [←h]
  unfold BootstrapPrefix.writeLoad putSlots
  simp [loadKeys,List.foldlM]

theorem metadata_eq (fit : FitsAll (p.fields src) src.size) (owners : SymbolOwners.selections p.v src #[p.dyn,p.pool]=.ok os) :
    p.metadata src = .ok (emit src (os ++ schedule p.v.format 0 0 (p.fields src))) := by
  simp only [Placement.fields,FitsAll,List.forall_mem_append] at fit
  obtain ⟨⟨⟨dyn,prog⟩,pool⟩,rw'⟩:=fit
  unfold Placement.metadata
  rw [move1 p src dyn prog]
  simp only [bind,Except.bind]
  rw [move0 _ _ _ _ (by simpa only [emit_size] using pool)]
  dsimp only
  rw [load _ _ _ (by simpa only [emit_size] using rw')]
  dsimp only
  rw [SymbolOwners.owner_written _ _ _ _ (by simp) owners]
  congr 1
  simp [Placement.fields,schedule,List.filterMap_append,List.reverse_append,emit_append]
end EarlierRoot
