import SourceAcquisition
import OldQualify
import ForcedRun
open Patchelf Patchelf.Elf ClassView StoredNeeded Patchelf.CLI
open ResolutionCache ResolutionCache.Phases OriginalComparison.ForceCLI
namespace CacheFitImage

def qualify (src text : ByteArray) (dest : String) : Except String
    ((ws : Words) × {t // pathNameSource (emit src ws) = .ok (some t)}) := do
  let pe ← (parse src).mapError (fun _ => "invalid original ELF")
  let some a := sourceReady src pe.elf | throw "missing original cache source"
  let f ← OriginalComparison.qualify (singleOptions dest false) src text pe.elf
  let ws := f.words ++ a.x.val
  let ⟨ok⟩ ← Patchelf.Research.Soname.demand (Licensed src ws []) "overlapping source write conflicts"
  let ⟨v,hv⟩ ← marked (Projection.table src ws)
  let ⟨t,h,_⟩ ← CacheRoles.acquireImage src ws ok v ((Projection.view_eq a.enough ok).trans hv)
  return ⟨ws,t,h⟩
end CacheFitImage

def main (args : List String) : IO Unit := do
  let [file,request,expected] := args | throw (IO.userError "three paths")
  let src ← IO.FS.readBinFile file
  let text ← IO.FS.readBinFile request
  let ⟨ws,t,_⟩ ← IO.ofExcept (CacheFitImage.qualify src text "out")
  unless emit src ws == (← IO.FS.readBinFile expected) do throw (IO.userError "native bytes differ")
  IO.println s!"original-composed cache+path: {ws.length} source words; {t.linked.size} linked, {t.worlds.length} worlds; native bytes match"
