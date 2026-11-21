import PathScalarRecords
import CacheProjection
open Patchelf.Elf ClassView StoredNeeded ResolutionCache.Projection
open Patchelf.Research.PathPublication
namespace CacheRoles

structure SourceCoordinate (src : ByteArray) (ws : Words) (f : Format) (rows : Array (Nat × Nat)) (pool : ByteArray) where
  table : Span
  count : Nat
  poolFile : Span
  scalar : ∃ observed, qualifyFields f src ws table count = .ok observed ∧ observed.val = rows
  spelling : poolFile.bytes (emit src ws) = pool
end CacheRoles
