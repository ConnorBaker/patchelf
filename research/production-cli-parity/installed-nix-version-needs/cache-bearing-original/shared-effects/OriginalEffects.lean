import SourceAcquisition
import ForcedRun
import CacheObjectFinish
import RelocationOwner
import ModeOutcome
open Patchelf Patchelf.Elf ClassView StoredNeeded Patchelf.CLI
open ResolutionCache ResolutionCache.Phases OriginalComparison.ForceCLI
namespace CacheFitImage

def effects (src text : ByteArray) (dest : String) : Except String
    ((ws : Words) × {t // ∃ s n values,
      pathNameSource src = .ok (some s) ∧ pathNameSource (emit src ws)=.ok (some t) ∧
      MappedPathSet.initialObjectsAt src s=.ok values ∧
      MappedPathSet.initialObjectsAt (emit src ws) t=.ok (CacheObject.shift n values) ∧
      relocationViews src View.i386ProgramRoles DirectRelocations.sample =
        relocationViews (emit src ws) View.i386ProgramRoles DirectRelocations.sample}) := do
  let pe ← (parse src).mapError (fun _ => "invalid original ELF")
  let some a := sourceReady src pe.elf | throw "missing original cache source"
  let f ← OriginalComparison.qualify (singleOptions dest false) src text pe.elf
  let ws := f.words ++ a.x.val
  let ⟨ok⟩ ← Patchelf.Research.Soname.demand (Licensed src ws []) "overlapping source write conflicts"
  let ⟨v,hv⟩ ← marked (Projection.table src ws)
  let viewOut := (Projection.view_eq a.enough ok).trans hv
  let ⟨t,fresh,_⟩ ← CacheRoles.acquireImage src ws ok v viewOut
  let ⟨some s,orig⟩ ← marked (pathNameSource src) | throw "missing original path"
  let p ← CacheObject.sourcePlan src ws ok a.n s t
  let ⟨values,seen⟩ ← marked (MappedPathSet.initialObjectsAt src s)
  let ⟨rel⟩ ← Relocations.observed src ws a.old v a.source viewOut ok
  have objects := p.result t rfl rfl rfl
  return ⟨ws,t,s,a.n,values,orig,fresh,seen,by simpa [seen,Except.map] using objects,rel⟩
end CacheFitImage

def main (args : List String) : IO Unit := do
  let [file,request,expected] := args | throw (IO.userError "three paths")
  let src ← IO.FS.readBinFile file
  let text ← IO.FS.readBinFile request
  let ⟨ws,t,_⟩ ← IO.ofExcept (CacheFitImage.effects src text "out")
  unless emit src ws == (← IO.FS.readBinFile expected) do throw (IO.userError "native bytes differ")
  IO.println s!"{ws.length} original words; registered object values/relocations across both actions; {t.worlds.length} worlds; native bytes match"
