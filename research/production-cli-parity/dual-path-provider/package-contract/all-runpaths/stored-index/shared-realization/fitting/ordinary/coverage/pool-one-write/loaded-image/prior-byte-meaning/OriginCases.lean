import Materialize
open Patchelf.Elf.ClassView FastOrigin LoadedPrototype
namespace FastOriginCases

private def file (start size : Nat) : LoadPages :=
  loadPages 4096 fun
    | .address | .offset => start
    | .fileSize | .memorySize => size
    | .flags => 4
    | _ => 0

/-- Adjacent, offset-aligned LOADs agree at every byte without electing one whole origin. -/
theorem conservative :
    pageOrigin [file 0 4096,file 4096 4096] ⟨0,8192⟩ = none ∧
      ∀ i < 8192, initialByte [file 0 4096,file 4096 4096] i = .file i := by
  refine ⟨rfl,?_⟩
  intro i hi
  simp [initialByte,file,loadPages,Span.overlaps]
  omega

/-- The origin is a coordinate; bytes of the partial last file page are zero, following pages fault. -/
theorem outsideFile :
    pageOrigin [file 0 8192] ⟨1,1⟩ = some 1 ∧ initialOffset [file 0 8192] 1 1 = .ok none ∧
    pageOrigin [file 0 8192] ⟨4096,1⟩ = some 4096 ∧
      initialOffset [file 0 8192] 1 4096 = .error "i386 mapping extends past its backing file" :=
  by simp [pageOrigin,initialOffset,initialByte,file,loadPages,Span.overlaps,Patchelf.Elf.Layout.roundUp,Id.run,need,pure,Except.pure,bind,Except.bind]
end FastOriginCases
