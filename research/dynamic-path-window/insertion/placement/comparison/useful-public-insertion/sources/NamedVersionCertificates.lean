import CheckedVersionSourceProfile
namespace ElfDenotation.TypedGapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore GapInsertion OwnerCatalogue VersionWindowReplay

/-- Run the original definition selector once, then certify both source profile obligations
present in the public caller. The certificate argument erases from the executable. -/
def certifyVersionInputs
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps) :
    Except String (PLift (VersionSourceProfile c need before.image.versionSelection ∧
      ∀ old, defFamily source before.image = .ok old → VersionSourceProfile c definition old)) := do
  let defSel ← MonadAttach.attach (defFamily source before.image)
  let check := versionSourceProfile? source before mode path rx rw relro ri wi li di sym got ss ps
  if accepted : check need before.image.versionSelection && check definition defSel.val then
    let checks := Bool.and_eq_true_iff.mp accepted
    return ⟨versionSourceProfile?_sound c checks.1,fun old observed => by
      cases Except.ok.inj (defSel.property.symm.trans observed)
      exact versionSourceProfile?_sound c checks.2⟩
  else throw "version source geometry or write separation unavailable"
end ElfDenotation.TypedGapInsertion
