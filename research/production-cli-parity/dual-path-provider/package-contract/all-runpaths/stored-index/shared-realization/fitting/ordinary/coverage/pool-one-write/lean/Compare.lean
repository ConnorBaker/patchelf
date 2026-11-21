import Single
open Patchelf Elf ClassView MappedPathSet
namespace SingleComparison
example : @MappedPathSet.role = (fun src v r linked tag protect absent ms ss counted =>
    Single.role src v r linked tag protect absent ms ss counted) := rfl
example : @MappedPathSet.prepare = (fun src s tag protect absent ms ss counted =>
    Single.prepare src s tag protect absent ms ss counted) := rfl
end SingleComparison
