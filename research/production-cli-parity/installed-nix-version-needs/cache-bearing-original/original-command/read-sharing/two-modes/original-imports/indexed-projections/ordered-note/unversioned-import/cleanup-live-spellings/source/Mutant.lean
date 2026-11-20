import LivePlan
import CacheModeQualified
open Patchelf Patchelf.Elf ClassView StoredNeeded Patchelf.CLI MappedPathSet ResolutionCache.Phases CacheFitImage CacheFitImage.TwoMode
open Patchelf.Research.Soname
private def status (e : Except String α) := match e with | .ok _ => "ok" | .error s => s
def runCase (src : ByteArray) (text : String) (force : Bool) : Except String String := do
  let pe ← (parse src).mapError (fun _ => "parse")
  let a ← actionSource force (actualPhase force) (FileTrailer.split src pe.elf).body text.toUTF8 pe "dst" #["source"]
  let some b := sourceReady src pe.elf | throw "erase"
  let ⟨q,valid⟩ ← licensedNotes src b a.f.words
  let ws := a.f.words ++ b.x.val
  have hv : view (emit src ws) = .ok b.v := by simpa only [ws,emit_join] using q.values.1
  let some s ← pathNameSource src | throw "roles"
  let actual := emit src ws
  let proof := CleanupProof.Live.qualify src s ws valid b.v hv
  let old := CleanupProof.planned src s ws valid b.v hv
  let cleanupOut ← cleanup src s actual
  let oldPools ← pools src s
  let ⟨t,_,_⟩ ← CacheRoles.acquireImage src ws valid b.v hv
  let newPools ← CacheFitImage.poolReads (ResolutionCache.Projection.window src ws)
    (fun layers => t.view.runtimeOrigin (some layers) src) t
  let live ← CleanupProof.Live.enroll t newPools []
  let os ← CleanupProof.oldOccurrences oldPools
  let some (prev,span) := os.head? | throw "no old path"
  let unchanged := (List.range prev.size).filter fun i => actual[span.pos+i]? == prev[i]?
  let coveredOffsets := (List.range prev.size).filter fun i => CleanupProof.Live.covered live (span.pos+i)
  let pos := span.pos+3
  let byte := src[pos]!
  let altered : Words := (⟨pos,1⟩,ByteArray.mk #[byte]) :: ws.map fun (s,p) =>
    (s, if s.pos ≤ pos && pos < s.pos+s.len then p.set! (pos-s.pos) byte else p)
  let ⟨ok⟩ ← demand (Licensed src altered []) "mutant inconsistent"
  let ⟨room⟩ ← demand (64 ≤ src.size) "header"
  let ⟨mv,mt⟩ ← marked (ResolutionCache.Projection.table src altered)
  let mutant := emit src altered
  let rejected := CleanupProof.Live.qualify src s altered ok mv ((ResolutionCache.Projection.view_eq room ok).trans mt)
  let got ← cleanup src s mutant
  return s!"force={force} text={text} shared={span.pos} unprotected={pos} oldByte={byte} planned={repr mutant[pos]?} scrubbed={repr got[pos]?} source={status rejected} fixed={got == mutant}"
def main (args : List String) : IO Unit := do
  let src ← IO.FS.readBinFile args.head!
  for force in [false,true] do
    for text in ["$O"] do IO.println (repr (runCase src text force))
