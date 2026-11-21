import MovedLaw
import MovedObjects
open Patchelf Elf ClassView StoredNeeded MappedPathSet PoolSource PoolIndex Staged I386Image
namespace Moved

structure Scrub {s : Start src raw force} (q : Second s) where
  occurrences : Occurrences
  words : Words
  reads : List Span
  license : LicensedAfter src (combined q).words words reads
  done : cleanup src s.source q.result (moved:=true)=.ok (emit q.result words)

def schedule {s : Start src raw force} (q : Second s) (c : Context q)
    (allowed : supported s.source true=true)
    (versions : E {spans // versionResources q.result c.target=.ok spans}) : E (Scrub q) := do
  let p := combined q
  let b := file src p.words s.plan.area (copied s.plan raw)
  have actual : b=SourceReads.actual q.result := by rw [result_combined q]; exact file_eq c.wire
  let ⟨prepared,pr⟩ ← getRead (prepareAt (sparseInput src p.words) c.target 29 false false [] [] none)
  let ⟨old,op⟩ ← getRead (pools src s.source)
  let ⟨new,np⟩ ← getRead (poolsAt b c.target)
  let ⟨vs,ver⟩ ← versions
  let ⟨(occ,rs),fr⟩ ← getRead (front b c.target (vs++prepared.reads) old new)
  let ⟨os,objs⟩ ← objects q c.target c.wire (occ.map Prod.snd)
  let ⟨(ws,reads),ru⟩ ← getRead (runs b c.target new occ (os++rs))
  let ⟨ok⟩ ← demand (LicensedAfter src p.words ws reads) "old names overlap an elected resource"
  return ⟨occ,ws,reads,ok,by
    rw [actual,pools_actual] at np
    rw [actual] at fr ru
    rw [sparse_eq,actualPrepare] at pr
    have pr' : prepare q.result c.target 29 false=.ok prepared := (result_combined q) ▸ pr
    rw [cleanup_eq c.seen allowed c.allowed pr' op np ver,fr]
    change (objectProtectionAt q.result c.target (pure (occ.map Prod.snd)) >>= _) = _
    rw [objs]
    change (runs (SourceReads.actual q.result) c.target new occ (os++rs) >>= _) = _
    rw [ru]
    apply DynamicRows.write_useful
    rw [result_combined q]
    exact license_eq.mp ok⟩

end Moved
