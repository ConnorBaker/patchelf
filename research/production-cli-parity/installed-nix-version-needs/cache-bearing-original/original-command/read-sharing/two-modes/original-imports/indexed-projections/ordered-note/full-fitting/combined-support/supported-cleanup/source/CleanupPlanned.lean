import CleanupIdentity
import CleanupSource
import PoolOrigins
import SourceAcquisition
import SonameProjection
namespace CleanupProof
set_option linter.unusedSimpArgs false
local instance : LawfulBEq ByteArray := Patchelf.Elf.ClassView.byteArrayLawfulBEq
open Patchelf.Elf ClassView StoredNeeded ResolutionCache.Projection MappedPathSet
theorem byte_planned (src : ByteArray) (ws : Words) (licensed : Licensed src ws []) (pos : Nat) :
    (window src ws ⟨pos,1⟩)[0]? = (emit src ws)[pos]? := by
  rw [← window_eq licensed]
  change ((emit src ws).extract pos (pos+1))[0]? = _
  by_cases h : pos < (emit src ws).size
  · rw [getElem?_pos (emit src ws) pos h]
    have h0 : 0 < ((emit src ws).extract pos (pos+1)).size := by simp only [ByteArray.size_extract,emit_size]; simp only [emit_size] at h; omega
    rw [getElem?_pos ((emit src ws).extract pos (pos+1)) 0 h0]
    simp only [ByteArray.getElem_extract,Nat.add_zero]
  · rw [getElem?_neg (emit src ws) pos h]
    apply getElem?_neg
    simp only [ByteArray.size_extract,emit_size]; simp only [emit_size] at h; omega

open Patchelf.Research.Soname

def allChanged (src : ByteArray) (ws : Words) (oldPools : List (PathNameRole × Span)) : Bool :=
  oldPools.all fun (role,area) => role.rows.all fun (tag,index) =>
    if pathTag tag then match (StringTable.mk role.pool).lookup index with
      | none => true
      | some old => (List.range old.size).all fun i =>
        !((window src ws ⟨area.pos+index+i,1⟩)[0]? == old[i]?)
    else true

def noCopied (oldPools newPools : List (PathNameRole × Span)) : Bool :=
  (oldPools.zip newPools).all fun ((oldRole,_),(newRole,_)) =>
    oldRole.rows.all fun (tag,index) =>
      if pathTag tag then match (StringTable.mk oldRole.pool).lookup index with
        | none => true
        | some old => !(newRole.pool.extract index (index+old.size+1) == old.push 0)
      else true

theorem changed_sound (src : ByteArray) (ws : Words) (valid : Licensed src ws [])
    (seen : allChanged src ws oldPools = true) :
    ∀ op ∈ oldPools, ∀ tag index, (tag,index) ∈ op.1.rows → pathTag tag = true →
      ∀ old, (StringTable.mk op.1.pool).lookup index = some old →
        ∀ i, i < old.size → ((emit src ws)[op.2.pos+index+i]? == old[i]?) = false := by
  intro op member tag index row path old lookup i hi
  have h := (List.all_eq_true.mp seen) op member
  dsimp only at h
  have h := (Array.all_eq_true'.mp h) (tag,index) row
  simp only [path,↓reduceIte,lookup] at h
  have h := (List.all_eq_true.mp h) i (by simpa using hi)
  simpa only [Bool.not_eq_true',byte_planned src ws valid] using h

theorem copied_sound (seen : noCopied oldPools newPools = true) :
    ∀ pair ∈ oldPools.zip newPools, ∀ tag index,
      (tag,index) ∈ pair.1.1.rows → pathTag tag = true → ∀ old,
      (StringTable.mk pair.1.1.pool).lookup index = some old →
      (pair.2.1.pool.extract index (index+old.size+1) == old.push 0) = false := by
  intro pair member tag index row path old lookup
  have h := (List.all_eq_true.mp seen) pair member
  dsimp only at h
  have h := (Array.all_eq_true'.mp h) (tag,index) row
  simpa only [path,↓reduceIte,lookup,Bool.not_eq_true'] using h

/-- Original pools and planned byte/role reads; no cleanup/target-parser test. -/
def planned (src : ByteArray) (before : PathNameSource) (ws : Words)
    (valid : Licensed src ws []) (v : View) (viewOut : view (emit src ws) = .ok v) :
    Except String (PLift ((cleanup src before (emit src ws)).toOption.getD (emit src ws) = emit src ws)) := do
  let ⟨target,read,_veq⟩ ← CacheRoles.acquireImage src ws valid v viewOut
  let ⟨oldPools,oldRead⟩ ← marked (pools src before)
  let ⟨newPools,newRead⟩ ← marked (CacheFitImage.poolReads (window src ws)
    (fun layers => target.view.runtimeOrigin (some layers) src) target)
  let ⟨changed⟩ ← demand (allChanged src ws oldPools = true) "original path bytes still agree"
  let ⟨copied⟩ ← demand (noCopied oldPools newPools = true) "copied obsolete spelling remains"
  have newRead : pools (emit src ws) target = .ok newPools :=
    (CacheFitImage.pools_from_original src ws target valid).trans newRead
  return ⟨cleanup_fixed src (emit src ws) before target oldPools newPools read oldRead newRead
    (changed_sound src ws valid changed) (copied_sound copied)⟩
/-- Preserve the historical skip domain before acquiring planned cleanup roles. -/
def cleanupAt (src : ByteArray) (before : PathNameSource) (ws : Words)
    (valid : Licensed src ws []) (v : View) (viewOut : view (emit src ws) = .ok v) :
    Except String (PLift ((cleanup src before (emit src ws)).toOption.getD (emit src ws) = emit src ws)) := do
  if skip : supported before = false ∨ bounded before = false then
    return ⟨Patchelf.Research.Fitting.ordinary_cleanup src (emit src ws) before skip⟩
  else planned src before ws valid v viewOut
end CleanupProof
#print axioms CleanupProof.planned
