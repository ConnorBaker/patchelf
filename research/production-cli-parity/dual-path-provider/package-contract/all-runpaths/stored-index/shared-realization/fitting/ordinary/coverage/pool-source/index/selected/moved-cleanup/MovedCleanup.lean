import MovedCaller
import VersionForecast
open Patchelf Elf ClassView MappedPathSet PoolSource
namespace Moved
/-- Original-only qualification through the actual reached moved-pool cleanup. -/
def qualify (src raw : ByteArray) : E (Result src raw) :=
  fromSource src raw fun q c => MovedVersions.forecast q c.target c.wire
end Moved
