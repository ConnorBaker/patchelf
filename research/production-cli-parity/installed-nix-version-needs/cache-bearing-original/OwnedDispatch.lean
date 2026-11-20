import ForceActions
namespace Patchelf.Research.FreshPath
open Elf CLI
theorem owned_dispatch (opts : Options) (dest : String) (files : Array String) (src text : ByteArray)
    (pe : ParsedElf) (named : ((pe.elf.findIdxByName ".dynamic".toUTF8).bind (pe.elf.sections[·]?)).any
      (·.type == Layout.ShType.SHT_NOBITS) = false)
    (rp : Run.dynStrings pe.elf .runpath = .ok runpaths) (op : Run.dynStrings pe.elf .rpath = .ok rpaths)
    (changed : (runpaths.getLast?.orElse (fun _ => rpaths.getLast?) != some text) = true)
    (nonempty : text.isEmpty = false) :
    (flagRunActions {flags := ["--force-rpath"], values := [("--output",.inl dest),("--set-rpath",.inr text)],files := files} opts true).run
        (initialPathState src pe) = (do flagDropResolutionCache; flagReplacePathBytes opts text : FlagRun Unit).run (initialPathState src pe) := by
  rw [dispatch_when opts dest files src text pe named rp op]
  simp at changed
  simp [changed,nonempty]
end Patchelf.Research.FreshPath
#print axioms Patchelf.Research.FreshPath.owned_dispatch
