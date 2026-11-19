import StrippedRuntimeRemoval
namespace ElfDenotation.StrippedRemoval
open Growth NameOnly.RuntimeCore LocalRoles.RoleCore

/-- Execute only source selection/mapping and numeric clearance; return the
literal premises of the public joint theorem, without running the writer. -/
def admitRuntimeGOT (before : DirectBoundary.Boundary src) (count : Nat) :
    Except String {selected // selector before.image.dynamic.rows 3 = .ok selected ∧
      OptionalGOTResources before count selected} := do
  let selected ← MonadAttach.attach (selector before.image.dynamic.rows 3)
  match chosen : selected.val with
  | none =>
    return ⟨none,chosen ▸ selected.property,by intro address h; cases h⟩
  | some address =>
    let extent ← MonadAttach.attach (mapExtent src before.image.programs address 8)
    if clear : Apart extent.val.offset 8 (position before count) 8 then
      have fields := mapExtent_fields extent.property
      have nowrap : address+8 ≤ 2^64 := by simpa only [fields.1,fields.2] using extent.val.noWrap
      have mapping : mapped (segments before.image.programs) address 8 = .ok extent.val.offset := by
        simpa only [fields.1,fields.2] using extent.val.mapping
      have fits : extent.val.offset+8 ≤ src.size := by simpa only [fields.2] using extent.val.fits
      return ⟨some address,chosen ▸ selected.property,by
        intro a eq
        cases Option.some.inj eq
        exact ⟨extent.val.offset,nowrap,mapping,fits,clear⟩⟩
    else throw "runtime PLTGOT word overlaps removed path tag"
end ElfDenotation.StrippedRemoval
