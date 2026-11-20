import PhysicalSlot
open Patchelf.Elf Patchelf.Elf.Adapter Patchelf.CLI
namespace Patchelf.Research.FittingSlot
theorem Accepted.valid_fit (a : Accepted src text e mode) (v : OriginalValidation e)
    (initial : a.typed.dynstr.bytes[0]? = some 0) (spare : 0 < a.start) :
    validateElfFile (putPool e a.pool ⟨rewritePathRange a.typed.dynstr.bytes a.start a.stop text⟩) = .ok () := by
  exact (a.before.pool.rewrite_valid (old := a.typed.dynstr) (text := text) a.before.templatePool v a.before.ordered a.before.bound
    a.before.fits initial spare).2
end Patchelf.Research.FittingSlot
#print axioms Patchelf.Research.FittingSlot.Accepted.valid_fit
