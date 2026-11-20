import OriginalGeometry
import LayoutTransfer
namespace Patchelf.Elf.ResolutionCache.Phases
open Std.Do ClassView StoredNeeded
private theorem put_keeps (src : ByteArray) (w : Span × ByteArray)
    (state : Bounded src) (off : Nat) (bytes : ByteArray) (mem : w ∈ state.val) :
    w ∈ (put src state off bytes).val := by
  change w ∈ (if off+bytes.size ≤ src.size then (⟨off,bytes.size⟩,bytes)::state.val else state.val)
  split
  · exact List.mem_cons_of_mem _ mem
  · exact mem

theorem symbolRows_member (src : ByteArray) (e : ElfFile) (note : Nat)
    (initial final : Bounded src) (w : Span × ByteArray) (member : w ∈ initial.val)
    (run : symbolRows (put src) (fun x => readByte src x.val) (get16 src) e note initial = .ok final) :
    w ∈ final.val := by
  let Held := {state : Bounded src // w ∈ state.val}
  let keep : Held → Nat → ByteArray → Held := fun state off bytes =>
    ⟨put src state.val off bytes,put_keeps src w state.val off bytes state.property⟩
  have transfer := symbol_transfer (fun x : Held => x.val) keep (put src)
    (by intros; rfl) (fun x => readByte src x.val.val) (fun x => readByte src x.val)
    (by intros; rfl) (fun x => get16 src x.val) (get16 src) (by intros; rfl)
    ⟨initial,member⟩ e note
  rw [transfer] at run
  cases result : symbolRows keep (fun x => readByte src x.val.val)
      (fun x => get16 src x.val) e note ⟨initial,member⟩ with
  | error err => simp [result,Except.map] at run
  | ok held =>
    simp [result,Except.map] at run
    exact run ▸ held.property
end Patchelf.Elf.ResolutionCache.Phases
#print axioms Patchelf.Elf.ResolutionCache.Phases.symbolRows_member
