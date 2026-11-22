import Payload
open Patchelf Elf ClassView StoredNeeded
namespace VersionSupport
def VirtualFrame (src : ByteArray) (ws : Words) (v : View) (ls : List LoadPages) (addr size : Nat) : Prop :=
  ∃ area, v.runtimeOrigin (some ls) src addr size = .ok area ∧ Licensed src ws [area]
theorem virtual_eq (h : VirtualFrame src ws v ls a n) :
    v.runtimeBytes (some ls) (emit src ws) a n = v.runtimeBytes (some ls) src a n := by
  obtain ⟨area,origin,live⟩ := h
  have same : v.runtimeOrigin (some ls) (emit src ws) a n = v.runtimeOrigin (some ls) src a n := by
    simp only [View.runtimeOrigin,emit_size]
    split <;> rfl
  simp [View.runtimeBytes,same,origin,emit_read (s:=area) live (by simp),pure,Except.pure]
end VersionSupport
