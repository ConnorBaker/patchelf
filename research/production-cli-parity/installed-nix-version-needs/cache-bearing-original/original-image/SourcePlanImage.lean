import SourceAcquisition
import OldQualify
open Patchelf Patchelf.Elf ClassView StoredNeeded Patchelf.CLI
open ResolutionCache ResolutionCache.Phases
namespace SourcePlanImage

def qualify (src text : ByteArray) (opts : Options) : Except String
    ((ws : Words) × {t // pathNameSource (emit src ws) = .ok (some t)}) := do
  let pe ← (parse src).mapError (fun _ => "invalid original ELF")
  let some a := sourceReady src pe.elf | throw "missing original cache source"
  let f ← OriginalComparison.qualify opts src text pe.elf
  let ws := f.words ++ a.x.val
  let ⟨ok⟩ ← Patchelf.Research.Soname.demand (Licensed src ws []) "overlapping source write conflicts"
  let ⟨v,hv⟩ ← marked (Projection.table src ws)
  let ⟨t,h,_⟩ ← CacheRoles.acquireImage src ws ok v ((Projection.view_eq a.enough ok).trans hv)
  return ⟨ws,t,h⟩
end SourcePlanImage

