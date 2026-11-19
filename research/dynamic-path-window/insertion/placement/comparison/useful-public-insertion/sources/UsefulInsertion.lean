import NamedPathBoundary
import NamedGNURoles
import CertifierComplete
import NormalizedPathMeaning
import PathlessPoolPrefix
import NamedDocumentImage
import NamedSymbolResources
import NamedHashResources
import NumericRetainedContext
import NamedOwnerAlignment
namespace ElfDenotation.TypedGapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument DirectBoundary
open NameOnly.RuntimeCore UsefulConstruction GapInsertion VersionWindowReplay NamedSectionTable DirectSpecification

/-- Source/request/resources for the pathless-source two-gap insertion policy.
No target read, target observation, scheduled-byte equality or writer WP is an input.
The public front door derives PlacementConditions from sourcePlacement?, which removes
the planner-prefix tests using actual pathless source facts. -/
structure UsefulInsertion
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (watch : InsertionContext.Watch) : Prop where
  document : DocumentResources c
  symbols : SymbolResources c
  hashes : HashResources c
  definitions : ∀ old, defFamily source before.image = .ok old →
    VersionSourceProfile c OwnerCatalogue.definition old
  roles : HashRoleStable before
  context : ContextReads.NumericContextResources c watch
  elected : InsertionContext.watch source before = .ok watch
  oldContext : ∃ old, InsertionContext.observe source before watch = .ok old
  oldGNU : ∃ old, GNURoleQuery.observe before.hash (GNURoleQuery.roles before.image) = .ok old
  aligned : CheckedGapInsertion.alignedImage before.image = true
  dynamicAlignment : addressAligned before.image.sections.rows (dynamicIndex before) (versionLocations c).1.address
  poolAlignment : addressAligned before.image.sections.rows (poolIndex before) (versionLocations c).2.address
  dynamicFileEight : (versionLocations c).1.offset % 8 = 0
  dynamicAddressEight : (versionLocations c).1.address % 8 = 0

/-- Independent source applicability implies success of the actual existing public
entrypoint, whose returned subtype carries actual Boundary readback and Effect. -/
theorem realize_useful
    (placement : sourcePlacement? true source before mode path rx rw relro dyn ri wi li di sym got ss ps = true)
    (watch : InsertionContext.Watch)
    (useful : UsefulInsertion (sourcePlacement_iff.mp placement) watch) :
    ∃ result, realize source (some (mode,path)) = .ok result := by
  let c := sourcePlacement_iff.mp placement
  have u : UsefulInsertion c watch := useful
  obtain ⟨w,scheduled,built,b,read,order,header,action,off,addr,sections,pool,
    meaning,versions,definitions,_,hash,_⟩ :=
    construct_boundary c u.document u.symbols u.hashes u.definitions
  have rows : b.image.sections.rows = ownedRows before (versionLocations c).1 (versionLocations c).2 := by
    rw [sections]; rfl
  have names : b.image.sections.names = before.image.sections.names := by rw [sections]; rfl
  have dWidth : (versionLocations c).1.address < 2^64 :=
    lt_of_le_of_lt (Nat.sub_le _ _) rw.address.isLt
  have pWidth : (versionLocations c).2.address < 2^64 := c.poolAddressWidth
  have aligned := aligned_image before b.image (versionLocations c).1 (versionLocations c).2 rows off addr
    u.aligned dWidth pWidth u.dynamicAlignment u.poolAlignment u.dynamicFileEight u.dynamicAddressEight
  have programs : b.image.programs = ContextReads.sourcePrograms c := by
    simp [ContextReads.sourcePrograms,action,Except.toOption]
  obtain ⟨context,oldContext⟩ := u.oldContext
  have newContext := ContextReads.observe_numeric c u.document u.context w scheduled oldContext b
    order header programs sections pool
  obtain ⟨oldGNU,oldHash⟩ := u.oldGNU
  have newHash : ∃ fresh, GNURoleQuery.observe b.hash (GNURoleQuery.roles b.image) = .ok fresh ∧
      fresh.val = oldGNU.val := by
    rw [hash]
    exact named_gnu_view before u.roles b.image rows names oldGNU oldHash
  obtain ⟨newGNU,newHash,gnu⟩ := newHash
  have effect := CheckedGapInsertion.effect_of_observations before b (some (mode,path)) watch context
    oldGNU newGNU u.aligned aligned oldContext newContext oldHash newHash
    (CheckedGapInsertion.entries_pathMeaning meaning)
    (by rw [versions]) (by rw [definitions]) gnu
    (by simp [ProgramSchedule.emit,ScheduleMaterialization.eagerBuffer_eq])
  obtain ⟨result,success,_⟩ := CheckedGapInsertion.realizeWith_success
    (fun before mode path => constructWithReuse true _ before mode path)
    source before watch (some (mode,path)) before.readback u.elected (w.emit source) b built read effect
  exact ⟨result,success⟩

end ElfDenotation.TypedGapInsertion
