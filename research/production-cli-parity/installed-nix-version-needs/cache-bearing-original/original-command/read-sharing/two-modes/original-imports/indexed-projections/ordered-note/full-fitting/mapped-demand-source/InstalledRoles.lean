import FullProjectedRole
import OldQualify
open Patchelf.Elf ClassView StoredNeeded MappedRequirements CacheFitImage CacheRoles
open ResolutionCache.Phases
private def run (src text : ByteArray) (force : Bool) : Except String (List (Nat × List Nat)) := do
  let .ok pe := parse src | throw "original parse failed"
  let body := (FileTrailer.split src pe.elf).body
  let some cache := sourceReady body pe.elf | throw "original cache unsupported"
  let small := emit body cache.x.val
  let .ok clean := parse small | throw "clean parse failed"
  let plan ← OriginalComparison.qualify {forceRpath:=force} small text clean.elf
  let ⟨source,old⟩ ← marked (pathNameSource small)
  let some s := source | throw "no path source"
  let mut checked := []
  for w in s.worlds.attach do
    let mut counts := []
    for u in w.val.2.attach do
      let r := u.val
      let ⟨(_,ds),_⟩ ← FitRights.selected plan s old w.val w.property r u.property
      counts := counts ++ [ds.length]
    checked := checked ++ [(w.val.1,counts)]
  return checked
def main (args : List String) : IO Unit := do
  let [input,request,mode] := args | throw (IO.userError "input request default|forced")
  let report ← IO.ofExcept (run (← IO.FS.readBinFile input) (← IO.FS.readBinFile request) (mode=="forced"))
  IO.println (repr report)
