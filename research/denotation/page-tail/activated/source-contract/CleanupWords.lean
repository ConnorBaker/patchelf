import Image
import MovedSchedule
import VersionForecast
open Patchelf Elf ClassView MappedPathSet PoolSource PoolIndex Staged StoredNeeded I386Image
namespace Moved.Image

def scrub (r : Moved.Image src) (target : PathNameSource) (seen : pathNameSource r.clean=.ok (some target))
    (sb : supported r.before true=true) (st : supported target true=true) :
    E {ws // cleanup src r.before r.clean (moved:=true)=.ok (emit r.clean ws)} := do
  let b := r.file
  let ⟨p,pr⟩ ← getRead (prepareAt (sparseInput src r.combinedWords) target 29 false false [] [] none)
  let ⟨old,op⟩ ← getRead (pools src r.before)
  let ⟨new,np⟩ ← getRead (poolsAt b target)
  let ⟨vs,ver⟩ ← getRead (MovedVersions.spans b target)
  let ⟨(occ,rs),fr⟩ ← getRead (front b target (vs++p.reads) old new)
  let ⟨os,objs⟩ ← getRead (Moved.protection b target (pure (occ.map Prod.snd)))
  let ⟨(ws,reads),ru⟩ ← getRead (runs b target new occ (os++rs))
  let ⟨ok⟩ ← demand (LicensedAfter src r.combinedWords ws reads) "cleanup assignments overlap a retained read"
  return ⟨ws,by
    dsimp only [b] at np ver fr objs ru
    rw [r.fileActual,pools_actual] at np
    rw [r.fileActual,MovedVersions.spans_actual] at ver
    rw [r.fileActual] at fr ru
    rw [r.fileActual,Moved.protection_actual] at objs
    rw [sparse_eq,actualPrepare,←r.clean_eq] at pr
    rw [Moved.cleanup_eq seen sb st pr op np ver,fr]
    change (objectProtectionAt r.clean target (pure (occ.map Prod.snd)) >>= _) = _
    rw [objs]
    change (runs (SourceReads.actual r.clean) target new occ (os++rs) >>= _) = _
    rw [ru]
    apply DynamicRows.write_useful
    rw [r.clean_eq]
    exact license_eq.mp ok⟩

def owners (r : Moved.Image src) : E (PLift
    (∃ old, ownedSectionSymbols src=.ok old ∧ ownedSectionSymbols r.clean=.ok old)) := do
  let m := r.model r.before.view.format
  let ⟨g⟩ ← m.enroll
  let ⟨old,ori⟩ ← getRead (ownedSectionSymbols src)
  let ⟨new,projection⟩ ← getRead (StageOwners.ownersAt m.v (r.file.field m.v.format))
  let ⟨same⟩ ← demand (old=new) "allocated section symbol meaning changed"
  return ⟨by
    rw [r.fileActual] at projection
    have parsed : view r.clean=.ok m.v := r.modelOut _ ▸ m.parsed g
    have observed : ownedSectionSymbols r.clean=.ok new := by rw [StageOwners.originalOwners,parsed]; exact projection
    exact ⟨old,ori,same ▸ observed⟩⟩
end Moved.Image
