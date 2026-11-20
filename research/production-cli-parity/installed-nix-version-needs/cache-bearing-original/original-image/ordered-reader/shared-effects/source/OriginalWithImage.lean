import OriginalImage
import OldQualify
open Patchelf Patchelf.Elf ClassView StoredNeeded Patchelf.CLI
open ResolutionCache ResolutionCache.Phases
namespace SourcePlanImage.Original

def withImage (src text : ByteArray) (opts : Options)
    (use : {e : ElfFile} → (a : Ready src e) → (f : OriginalComparison.Source opts src text e) →
      let ws := f.words ++ a.x.val
      Licensed src ws [] → (v : View) → view (emit src ws) = .ok v →
      (t : PathNameSource) → pathNameSource (emit src ws) = .ok (some t) → Except String α) :
    Except String α := do
  let pe ← (parse src).mapError (fun _ => "invalid original ELF")
  let some a := sourceReady src pe.elf | throw "missing original cache source"
  let f ← OriginalComparison.qualify opts src text pe.elf
  let ws := f.words ++ a.x.val
  let ⟨ok⟩ ← Patchelf.Research.Soname.demand (Licensed src ws []) "overlapping source write conflicts"
  let ⟨v,hv⟩ ← marked (Projection.table src ws)
  let geom := (Projection.view_eq a.enough ok).trans hv
  let ⟨t,h,_⟩ ← CacheRoles.Original.acquireImage src ws ok v geom
  use a f ok v geom t h

def qualify (src text : ByteArray) (opts : Options) : Except String
    ((ws : Words) × {t // pathNameSource (emit src ws) = .ok (some t)}) :=
  withImage src text opts fun a f _ _ _ t read => return ⟨f.words ++ a.x.val,t,read⟩
end SourcePlanImage.Original

