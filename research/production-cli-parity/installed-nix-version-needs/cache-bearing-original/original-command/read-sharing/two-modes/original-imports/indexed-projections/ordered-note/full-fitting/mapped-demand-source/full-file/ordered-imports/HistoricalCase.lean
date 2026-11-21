import SplitDemandLicense
import SourceImports
import DefaultPhase
open Patchelf.Elf ClassView StoredNeeded CacheFitImage.TwoMode ResolutionCache.Phases
private def phases : (b : Bool) → Phase b
  | true => forcedPhase
  | false => fun src text _ a mid f => CacheFitImage.defaultPhase src text a mid f.plan rfl
def run (src text : ByteArray) (force : Bool) : Except String (List (Nat × List Nat)) := do
  let some p := licensedBuild force (phases force) src text "dst" #["file"] | throw "initial plan"
  let q := p.val.2
  let ws := q.a.f.plan.words ++ q.b.x.val
  have selected : view (emit src ws)=.ok q.b.v := by simpa only [emit_join] using q.noteWords.values.1
  let ⟨s,t,h⟩ ← sourceModePairAt q p.property q.b.v ((ResolutionCache.Projection.view_eq q.b.enough p.property).symm.trans selected)
  let ⟨_rights⟩ ← OrderedImports.source src ws s t (OrderedImports.symbols_of_meaning h.down.2.2.1)
  return s.worlds.map fun (n,rs) => (n,rs.map fun r => r.uses.size)
def main (args : List String) : IO Unit := do
  let [src,request,mode] := args | throw (IO.userError "source request mode")
  IO.println (repr (← IO.ofExcept (run (← IO.FS.readBinFile src) (← IO.FS.readBinFile request) (mode=="forced"))))
