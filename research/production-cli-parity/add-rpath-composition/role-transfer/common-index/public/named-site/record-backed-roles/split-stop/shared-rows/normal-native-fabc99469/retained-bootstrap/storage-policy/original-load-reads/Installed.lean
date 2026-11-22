import Schedule
open Patchelf Elf ClassView StoredNeeded PoolAppend
namespace EarlierRoot
variable (p : Placement) (src : ByteArray)
def Placement.Sized : Prop := ∀ m ∈ [p.dyn,p.pool], m.file.len=m.payload.size ∧ m.file.pos+m.file.len ≤ src.size
instance : Decidable (p.Sized src) := by unfold Placement.Sized; infer_instance

theorem install_eq (b : ByteArray) (fits : p.Sized b) :
    installMoves b 0 0 #[p.dyn,p.pool] = emit b p.payloads := by
  obtain ⟨dlen,dbound⟩:= fits p.dyn (by simp)
  obtain ⟨slen,sbound⟩:= fits p.pool (by simp)
  let middle := oneCopy b p.dyn.file.pos p.dyn.payload
  have mid : middle.size=b.size := by change (emit b [(p.dyn.file,p.dyn.payload)]).size=b.size;apply emit_size
  have dyn : p.dyn.payload.copySlice 0 b p.dyn.file.pos p.dyn.file.len = middle := by
    dsimp only [middle,oneCopy];rw [Nat.min_eq_left (by omega),dlen]
  have pool : p.pool.payload.copySlice 0 middle p.pool.file.pos p.pool.file.len = oneCopy middle p.pool.file.pos p.pool.payload := by
    unfold oneCopy;rw [Nat.min_eq_left (by omega),slen]
  change p.pool.payload.copySlice 0 (p.dyn.payload.copySlice 0 b p.dyn.file.pos p.dyn.file.len) p.pool.file.pos p.pool.file.len=_
  rw [dyn,pool]
  rfl

def Placement.realize : Except String ByteArray := do
  return installMoves (← p.metadata src) 0 0 #[p.dyn,p.pool]
theorem realize_eq (fit : FitsAll (p.fields src) src.size) (owners : SymbolOwners.selections p.v src #[p.dyn,p.pool]=.ok os)
    (sized : p.Sized src) : p.realize src=.ok (emit src (p.words src os)) := by
  simp only [Placement.realize,metadata_eq p src fit owners,bind,Except.bind,pure,Except.pure]
  rw [install_eq p _ (by simpa only [Placement.Sized,emit_size] using sized)]
  simp only [Placement.words,emit_append]
end EarlierRoot
