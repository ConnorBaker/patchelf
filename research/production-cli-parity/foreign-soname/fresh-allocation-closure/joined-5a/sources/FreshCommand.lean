import FreshVersionUseful
import AllocCache
import SonamePublication

namespace Patchelf.Research.FreshSoname
open Elf CLI ClassView StoredNeeded SonameAllocation SonameVerdef

structure Publishing (src text : ByteArray) where
  family : VersionReady src text 4096
  cache : Cache.Source family.operation.a.v src (family.operation.a.payload src text)
    (P family.operation.a src text)
  spans : List Span
  before : (noRuntimeCache src.size).run src = .ok ((),spans)
  foreign : (src[4]? == some 1 || src[5]? == some 2) = true

def readPublishing (src text : ByteArray) : Except String (Publishing src text) := do
  let q ← readVersionReady src text 4096
  let cache ← Cache.prepare q.operation.a.v src (q.operation.a.payload src text) (P q.operation.a src text)
  let ⟨((),ss),hs⟩ ← marked ((noRuntimeCache src.size).run src)
  let ⟨hf⟩ ← requireFact ((src[4]? == some 1 || src[5]? == some 2) = true) "foreign class dispatch"
  return ⟨q,cache,ss,hs,hf⟩

theorem command_useful {src text : ByteArray} (source : (readPublishing src text).isOk = true)
    (word dest : String) (initial entered : Void IO.RealWorld)
    (resolved : resolvePathValue word 2 true initial = .ok text entered)
    (literal : dest.startsWith "@" = false) (named : dest ≠ "")
    (reached : NeededPublic.Reached src entered) :
    ∃ out before extent seen, main (SonamePublication.argv word dest) initial = NeededPublic.command dest out entered ∧
      setClassSoname src text 4096 false = .ok out ∧
      (do let v ← view src; v.stringRoles src) = .ok [before,before] ∧
      (do let v ← view out; v.stringRoles out) = .ok [sonameRequest before text,sonameRequest before text] ∧
      retainRuntimeRelocations src out = .ok () ∧
      Linked.observe src = .ok seen ∧ Linked.observe out = .ok seen ∧
      Runtime.observe extent src = .ok (seen.rows,seen.names) ∧ Runtime.observe extent out = .ok (seen.rows,seen.names) := by
  cases h : readPublishing src text with
  | error why => simp [h,Except.isOk,Except.toBool] at source
  | ok c =>
    let q := c.family.operation
    obtain ⟨mid,built,set,parsed,roles,_,retain⟩ := realizes q false
    obtain ⟨linked,runtime⟩ := c.family.versions.onStage q.geo q.viewReads q.shape q.computed built
    have publish := SonamePublication.main_output_at word dest text src _ initial entered resolved literal named
      reached c.foreign q.gates.parsed q.dso q.initial set (SonamePublication.other_of_format q.viewReads.id q.machine) c.before (Cache.output q.geo built c.cache)
    exact ⟨_,q.a.refs,c.family.versions.extent,c.family.versions.seen,publish,set,by simp only [q.gates.parsed,q.initial,Bind.bind,Except.bind],
      by simp only [parsed,roles,Bind.bind,Except.bind],retain,c.family.versions.linkedSource,linked,
      c.family.versions.runtimeSource,runtime⟩

#print axioms command_useful
end Patchelf.Research.FreshSoname
