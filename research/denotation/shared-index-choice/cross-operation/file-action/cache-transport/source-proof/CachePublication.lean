import CacheFileSource
import ErasedObjects
open Patchelf Elf ClassView CLI StoredNeeded
namespace CacheFile
/-- Use only the typed original cache-erasure plan, registered source records and their write permissions
to transport the first object read. Dependent replacement choices use the resulting file. -/
def fromOriginal (src : ByteArray) (pairs : List Names) (ids : List ObjectId) (dest : String) :
    Except String (Effect src pairs ids dest) :=
  qualified (fun a _ moved old _ _ => ErasedObjects.fromOriginal a moved old) src pairs ids dest
end CacheFile
