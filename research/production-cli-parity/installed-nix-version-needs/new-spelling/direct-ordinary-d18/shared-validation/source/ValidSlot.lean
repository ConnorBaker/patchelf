import PhysicalSlot
import SourceValidation
open Patchelf.Elf Patchelf.Elf.Adapter Patchelf.CLI
namespace Patchelf.Research.FittingSlot
theorem Accepted.valid_fit (a : Accepted src text e mode) (v : OriginalValidation e)
    (initial : a.typed.dynstr.bytes[0]? = some 0) (spare : 0 < a.start) :
    validateElfFile (putPool e a.pool ⟨rewritePathRange a.typed.dynstr.bytes a.start a.stop text⟩) = .ok () := by
  let p : StringTable := ⟨rewritePathRange a.typed.dynstr.bytes a.start a.stop text⟩
  have sz : p.bytes.size = a.typed.dynstr.size :=
    VerdefPath.rewrite_size _ _ _ _ a.before.ordered a.before.bound a.before.fits
  have abi : p.AbiWellFormed := by
    refine ⟨pool_wf _ _ _ _ a.before.ordered a.before.bound a.before.fits,Or.inr ?_⟩
    exact (VerdefPath.rewrite_outside _ _ _ _ 0 a.before.ordered a.before.bound a.before.fits (.inl spare)).trans initial
  have s : SourceSize e a.pool p.bytes.size := sz.symm ▸ a.before.pool
  exact s.validator a.before.templatePool sz.symm abi v

end Patchelf.Research.FittingSlot
#print axioms Patchelf.Research.FittingSlot.Accepted.valid_fit
