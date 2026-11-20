import Patchelf.Elf.ClassPlacement
namespace Patchelf.Elf.ClassView
deriving instance ReflBEq, LawfulBEq for ByteArray
deriving instance ReflBEq, LawfulBEq for Format
deriving instance ReflBEq, LawfulBEq for RelocationTable

theorem actual_role_check (ran : retainRuntimeRelocations src dst = .ok ()) :
    runtimeRelocations src = runtimeRelocations dst := by
  by_cases eq : src=dst
  · rw [eq]
  · unfold retainRuntimeRelocations at ran
    cases a : runtimeRelocations src <;> cases b : runtimeRelocations dst <;>
      simp [eq,a,b,need,Bind.bind,Except.bind,Pure.pure,Except.pure] at ran ⊢
    exact ran
theorem actual_role_read (old : runtimeRelocations src = .ok value)
    (ran : retainRuntimeRelocations src dst = .ok ()) : runtimeRelocations dst = .ok value :=
  (actual_role_check ran).symm.trans old

end Patchelf.Elf.ClassView
