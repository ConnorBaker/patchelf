module
public import Patchelf.Elf.OrderedAdd
import all Patchelf.Elf.SourceInsertion.RowDecoder
import all Patchelf.Elf.StoredNeeded
@[expose] public section
open Patchelf Elf ClassView OrderedAdd StoredNeeded I386Image
set_option linter.unusedSimpArgs false
namespace CompiledDependencies
def nextByte (src : ByteArray) (ls : List LoadPages) (addr : Nat) : Except String UInt8 := do
  let o ← initialOffset ls src.size addr
  return (o.bind (src[·]?)).getD 0

theorem spell (src name : ByteArray) (ls : List LoadPages) (addr : Nat)
    (room : name.size<min (src.size+1) (2^32-addr))
    (each : ∀ i : Fin name.size, name[i]≠0 ∧ nextByte src ls (addr+i)=.ok name[i])
    (last : nextByte src ls (addr+name.size)=.ok 0) : mappedName src ls addr=.ok name := by
  let states : Nat → MProd (Option ByteArray) ByteArray := fun i => ⟨none,name.extract 0 i⟩
  let done : MProd (Option ByteArray) ByteArray := ⟨some name,name⟩
  have go (loop : Nat → _ → Except String (ForInStep _))
      (step : ∀ i<name.size, loop i (states i)=.ok (.yield (states (i+1))))
      (stop : loop name.size (states name.size)=.ok (.done done)) :
      forIn [:min (src.size+1) (2^32-addr)] ⟨none,ByteArray.empty⟩ loop=.ok done := by
    simpa [states] using CompactProof.scanUntil _ _ room states done loop step stop
  unfold mappedName
  dsimp only
  rw [go]
  · rfl
  · intro i hi
    obtain ⟨nz,h⟩ := each ⟨i,hi⟩
    unfold nextByte at h
    cases e : initialOffset ls src.size (addr+i) with
    | error why => simp [e,bind,Except.bind] at h
    | ok off =>
      have val : (off.bind (src[·]?)).getD 0=name[i] := by simpa [e,bind,Except.bind,pure,Except.pure] using h
      change name[i]≠0 at nz
      have step : (name.extract 0 i).push name[i]=name.extract 0 (i+1) := by
        apply ByteArray.ext
        simp only [ByteArray.data_push,ByteArray.data_extract,ByteArray.getElem_eq_getElem_data]
        rw [Array.extract_succ_right (by omega : 0<i+1) hi]
      simp [states,val,nz,step,bind,Except.bind,pure,Except.pure]
  · unfold nextByte at last
    cases e : initialOffset ls src.size (addr+name.size) with
    | error why => simp [e,bind,Except.bind] at last
    | ok off =>
      have val : (off.bind (src[·]?)).getD 0=0 := by simpa [e,bind,Except.bind,pure,Except.pure] using last
      simp [e,val,states,done,bind,Except.bind,pure,Except.pure]

def assignedByte (src : ByteArray) (ws : Words) (ls : List LoadPages) (addr : Nat) : Except String UInt8 := do
  let off ← initialOffset ls src.size addr
  return (off.bind fun j => src[j]?.map fun b => (assigned ws j).getD b).getD 0

theorem wire (src : ByteArray) (ws : Words) (ls : List LoadPages) (addr : Nat) :
    nextByte (emit src ws) ls addr=assignedByte src ws ls addr := by
  unfold nextByte assignedByte
  rw [emit_size]
  cases initialOffset ls src.size addr with
  | error e => rfl
  | ok o =>
    cases o with
    | none => rfl
    | some j =>
      by_cases h : j<src.size <;> simp [getElem?_def,emit_size,h,at_emit,bind,Except.bind]

theorem ofOption {r : Except String α} (h : r.toOption=some a) : r=.ok a := by cases r <;> simp_all [Except.toOption]

def predictedName (src : ByteArray) (ws : Words) (ls : List LoadPages) (addr : Nat) :
    Except String {name // mappedName src ls addr=.ok name ∧ mappedName (emit src ws) ls addr=.ok name} := do
  let ⟨name,seen⟩ ← getRead (mappedName src ls addr)
  let ⟨room⟩ ← demand (name.size<min (src.size+1) (2^32-addr)) "name exceeds registered read budget"
  let prop : Prop := ∀ i : Fin name.size, name[i.val]≠0 ∧ (assignedByte src ws ls (addr+i.val)).toOption=some name[i.val]
  let wanted : Except String (PLift prop) := demand prop "assigned name differs"
  let b ← wanted
  have bytes := b.down
  let ⟨last⟩ ← demand ((assignedByte src ws ls (addr+name.size)).toOption=some 0) "assigned terminator differs"
  return ⟨name,seen,spell _ _ _ _ (by simpa only [emit_size] using room)
    (fun i => ⟨(bytes i).1,(wire ..).trans (ofOption (bytes i).2)⟩) ((wire ..).trans (ofOption last))⟩
end CompiledDependencies
