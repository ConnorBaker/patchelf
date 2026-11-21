import Literal
namespace Patchelf.CLI.DebugCapacityProof
open Elf Elf.ClassView

theorem zero (p : Elf.ClassView.DebugCapacityProof.Source src)
    (source : ∀ w bytes w', IO.FS.readBinFile "INPUT" w = .ok bytes w' → bytes = src)
    (foreign : (src[4]? == some 1 || src[5]? == some 2) = true) (mips : linuxMips32 src = true)
    (proc : Bool) (w e l g r z : Void IO.RealWorld)
    (environment : (liftM (IO.getEnv "PATCHELF_DEBUG") : IO (Option String)) w = .ok setting e)
    (enabled : (Patchelf.Log.setEnabled setting.isSome) e = .ok () l)
    (logged : Patchelf.Log.debug "processing INPUT" l = .ok () g)
    (input : IO.FS.readBinFile "INPUT" g = .ok src r)
    (published : write p.out r = .ok () z) :
    runFlags argv proc w = .ok 0 z ∧
    Elf.ClassView.DebugCapacityProof.heading p.out = .ok (Elf.ClassView.DebugCapacityProof.ordered p.v.format p.rows) := by
  refine ⟨?_,p.active⟩
  rw [literal p source foreign mips]
  unfold program
  change EST.bind (EST.tryCatch _ _) _ w = _
  simp only [Bind.bind,instMonadEIO._aux_13,EST.bind,EST.tryCatch,environment,enabled,logged,input,published]
  rfl
#print axioms zero
end Patchelf.CLI.DebugCapacityProof
