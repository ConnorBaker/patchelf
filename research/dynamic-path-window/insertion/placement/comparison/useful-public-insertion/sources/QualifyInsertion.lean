import UsefulInsertion
import BasicInsertionAdmission
import NamedVersionCertificates
import NumericContextAdmission
import HashResourceCheck
import HashRoleCheck
namespace ElfDenotation.TypedGapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument DirectBoundary
open NameOnly.RuntimeCore UsefulConstruction GapInsertion VersionWindowReplay NamedSectionTable DirectSpecification

private def checkSource (condition : Bool) (label : String) : Except String (PLift (condition = true)) :=
  if accepted : condition = true then .ok ⟨accepted⟩ else .error label

/-- Construct the actual public source/resource witness using only original-file
observations and independent numeric/collision constraints. No target is constructed. -/
def qualifyUseful
    (placement : sourcePlacement? true source before mode path rx rw relro dyn ri wi li di sym got ss ps = true) :
    Except String (Σ watch : InsertionContext.Watch,
      PLift (UsefulInsertion (sourcePlacement_iff.mp placement) watch)) := do
  let c := sourcePlacement_iff.mp placement
  let watch ← MonadAttach.attach (InsertionContext.watch source before)
  let context ← MonadAttach.attach (InsertionContext.observe source before watch.val)
  let gnu ← MonadAttach.attach (GNURoleQuery.observe before.hash (GNURoleQuery.roles before.image))
  let versions ← certifyVersionInputs c
  let contextResources ← ContextReads.admitContext c watch.val
  let document ← checkSource (documentResourceCheck c) "source document resources"
  let symbols ← checkSource (symbolResourceCheck c) "source symbol resources"
  let hashes ← checkSource (hashResourceCheck c) "source hash resources"
  let roles ← checkSource (hashRoleCheck before) "source symbol roles"
  let aligned ← checkSource (CheckedGapInsertion.alignedImage before.image) "source alignment"
  let dynAlignment ← checkSource (addressAlignedCheck before.image.sections.rows (dynamicIndex before)
    (versionLocations c).1.address) "source DYNAMIC placement alignment"
  let poolAlignment ← checkSource (addressAlignedCheck before.image.sections.rows (poolIndex before)
    (versionLocations c).2.address) "source pool placement alignment"
  let dynFileEight ← checkSource (decide ((versionLocations c).1.offset % 8 = 0)) "DYNAMIC file word alignment"
  let dynAddressEight ← checkSource (decide ((versionLocations c).1.address % 8 = 0)) "DYNAMIC address word alignment"
  return ⟨watch.val,⟨{
    document := documentResourceCheck_sound c versions.down.1 document.down
    symbols := symbolResourceCheck_sound c symbols.down
    hashes := hashResourceCheck_sound c hashes.down
    definitions := versions.down.2
    roles := (hashRoleCheck_iff before).mp roles.down
    context := contextResources.down
    elected := watch.property
    oldContext := ⟨context.val,context.property⟩
    oldGNU := ⟨gnu.val,gnu.property⟩
    aligned := aligned.down
    dynamicAlignment := addressAlignedCheck_sound dynAlignment.down
    poolAlignment := addressAlignedCheck_sound poolAlignment.down
    dynamicFileEight := of_decide_eq_true dynFileEight.down
    dynamicAddressEight := of_decide_eq_true dynAddressEight.down }⟩⟩

end ElfDenotation.TypedGapInsertion
