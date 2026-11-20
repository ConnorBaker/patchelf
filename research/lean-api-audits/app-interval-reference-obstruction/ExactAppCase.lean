import AppIntervalContents
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Research
namespace NixReference
/-- Earlier exact-value application case in current actual membership semantics.
The historical PackageWatch.scan statement follows by its existing scan_eq. -/
theorem present_of_app_from_interval (width : key.size=32) (read : Apps.observe file regions=.ok rows)
    (world : (page,values)∈rows) (kept : key∈values) : query file key=true := by
  exact (query_iff_infix width).mpr (Apps.member_infix read world kept)
end NixReference
