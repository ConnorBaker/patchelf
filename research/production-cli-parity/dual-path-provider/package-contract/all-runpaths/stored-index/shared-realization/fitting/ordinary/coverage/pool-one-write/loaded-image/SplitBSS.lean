import Patchelf.Elf.ClassObjects
open Patchelf Elf ClassView

namespace LoadedFrame
def bss (start extent : Nat) : LoadPages :=
  loadPages 4096 (fun | .address => start | .memorySize => extent | .flags => 4 | _ => 0)
def whole := [bss 0 8192]
def split := [bss 0 4096,bss 4096 4096]

theorem everyAddress (i : Nat) : initialByte whole i = initialByte split i := by
  simp [whole,split,bss,loadPages,initialByte,Span.overlaps,List.foldl]
  split <;> split <;> simp_all <;> omega

theorem offsets (fileSize i : Nat) :
    initialOffset whole fileSize i = initialOffset split fileSize i := by
  unfold initialOffset
  rw [everyAddress]

theorem wholePayload (v : View) (src : ByteArray) : objectPayload v src whole ⟨0,8192⟩ = .ok (8192,none) := by rfl
theorem splitPayload (v : View) (src : ByteArray) (small : src.size < 8192) :
    objectPayload v src split ⟨0,8192⟩ = .error "unsupported i386 runtime extent" := by
  simp [objectPayload,show ¬8192 ≤ src.size by omega,split,bss,loadPages,Span.overlaps,View.runtimeBytes,View.runtimeOrigin,
    pageOrigin,need,pure,Except.pure,bind,Except.bind]
end LoadedFrame
