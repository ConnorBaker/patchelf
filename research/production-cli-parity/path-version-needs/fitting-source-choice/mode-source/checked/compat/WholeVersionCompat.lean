import WholeVersion
open Patchelf.Elf ClassView VersionSupport.PoolRecords
namespace VersionSupport.Fitting

abbrev versionAtRange (src text : ByteArray) (s : PathNameSource) (area : Span) (ix len : Nat) :=
  versionAtRangeOn src text s (rangeWords src text area ix len) area ix len

end VersionSupport.Fitting
