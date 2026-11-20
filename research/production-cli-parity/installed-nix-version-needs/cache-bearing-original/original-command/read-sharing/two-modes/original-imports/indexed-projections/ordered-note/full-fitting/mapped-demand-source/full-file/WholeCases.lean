import CompleteCells
import ElectedPoolPrefix
import DefaultPhase
open Patchelf.Elf ClassView StoredNeeded CacheRoles CacheFitImage.TwoMode ResolutionCache.Phases
private def phases : (b : Bool) → Phase b
  | true => forcedPhase
  | false => fun src text _ a mid f => CacheFitImage.defaultPhase src text a mid f.plan rfl
private def run (src text : ByteArray) (force : Bool) : Except String (List (Nat × List (Nat × Nat))) := do
  let some p := licensedBuild force (phases force) src text "/tmp/version-out" #["file"] | throw "source qualification"
  let q := p.val.2
  let ws := q.a.f.plan.words ++ q.b.x.val
  have selected : view (emit src ws) = .ok q.b.v := by simpa only [emit_join] using q.noteWords.values.1
  let ⟨s,t,_⟩ ← sourceModePairAt q p.property q.b.v ((ResolutionCache.Projection.view_eq q.b.enough p.property).symm.trans selected)
  let small := emit (FileTrailer.split src p.val.1.elf).body q.a.a.x.val
  let some rs ← pathNameSource small | throw "missing body roles"
  unless s.worlds.length==t.worlds.length && rs.worlds.length==t.worlds.length do throw "different page count"
  let mut result := []
  for ((w,u),b) in (s.worlds.zip t.worlds).zip rs.worlds do
    unless w.1==u.1 && u.1==b.1 && w.2.length==u.2.length && b.2.length==u.2.length do throw "different role counts"
    let mut counts := []
    for ((r,tgt),bodyRole) in (w.2.zip u.2).zip b.2 do
      let _ ← FitRights.completeCells src ws s.view r tgt
      let addr ← poolTag tgt.rows 5
      let n ← poolTag tgt.rows 10
      unless (← poolTag bodyRole.rows 5)==addr && (← poolTag bodyRole.rows 10)==n do throw "different pool tags"
      let some off := pageOrigin tgt.layers ⟨addr,n⟩ | throw "nonaffine full pool"
      unless pageOrigin bodyRole.layers ⟨addr,n⟩ == some off && off+n≤small.size do throw "pool crosses split"
      counts := counts ++ [(off,n)]
    result := result ++ [(w.1,counts)]
  return result
def main (args : List String) : IO Unit := do
  let [input,request,mode] := args | throw (IO.userError "input request mode")
  IO.println (repr (← IO.ofExcept (run (← IO.FS.readBinFile input) (← IO.FS.readBinFile request) (mode=="forced"))))
