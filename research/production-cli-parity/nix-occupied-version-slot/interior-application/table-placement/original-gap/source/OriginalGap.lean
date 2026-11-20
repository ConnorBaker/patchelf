import QualifiedChoice
import TableUseful
import TableCapture
open Patchelf Patchelf.CLI Patchelf.Elf Encoder FileTrailer Patchelf.Research.TablePlacement
namespace FixedOrigin

def original (opts : Options) (src text : ByteArray) : Except String
    (PLift (∃ p, parse src = .ok p ∧ RawEffect opts src p.elf text)) := do
  let h ← GrowRows.captureOriginal src text
  let ⟨effects⟩ ← qualified opts src h.parsed.elf text h.resources (fun e edited => do
    let r ← Patchelf.Research.TablePlacement.capture opts.pageSize e edited
    return ⟨r.placed,r.useful⟩)
  return ⟨h.parsed,h.read,effects⟩
end FixedOrigin
#print axioms FixedOrigin.original
