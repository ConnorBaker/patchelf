import InitialVersion
import SourceAcquisition
open Patchelf.Elf ClassView StoredNeeded ResolutionCache ResolutionCache.Phases
open Patchelf.Research.Soname
namespace CacheVersions

structure Acquired (src : ByteArray) (ws : Words) where
  original : PathNameSource
  projected : PathNameSource
  old : pathNameSource src = .ok (some original)
  fresh : pathNameSource (emit src ws) = .ok (some projected)
  versions : Readings src (emit src ws) original projected

def acquire (a : Ready src e) : Except String (Acquired src a.x.val) := do
  let ⟨s,original,oldView⟩ ← initial a
  let ⟨t,fresh,newView⟩ ← CacheRoles.acquireSource a
  let d ← certify a s t oldView newView
  return ⟨s,t,original,fresh,d⟩

#print axioms acquire
end CacheVersions
