import SourceSymbolElection
import DynamicEntryLaws
namespace ElfDenotation.RehomeReferences
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SectionVersions NameOnly.RuntimeCore
open UsefulConstruction DirectBoundary SharedDocument

theorem linked_facts (h : OwnerCatalogue.linkedPool rows row addr off size = .ok linked) :
    rows[field row .link]? = some linked.row ∧ field linked.row .kind = 3 ∧
    field linked.row .address = addr ∧ field linked.row .offset = off ∧ field linked.row .fileSize = size := by
  unfold OwnerCatalogue.linkedPool OwnerCatalogue.linkedRow at h
  split at h
  · rename_i r found
    simp only [Bind.bind,Except.bind] at h
    unfold require at h
    split at h <;> try contradiction
    cases h
    simp_all
    rename_i possible
    split at possible <;> simp_all
  · contradiction

theorem pool_reads (b : Boundary src) :
    selector b.image.dynamic.rows 5 = .ok (some b.image.dynamic.pool.address) ∧
    selector b.image.dynamic.rows 10 = .ok (some b.image.dynamic.pool.size) ∧
    SharedDynamicFormat.PoolGrounded src b.image.programs b.image.dynamic.pool := by
  have p := (SharedDynamicFormat.decode_sound _ (NeededSourceFacts.source_payload b)).2.1
  obtain ⟨a,n,g⟩ := SharedDynamicFormat.decodePool_selected p
  exact ⟨required_some a,required_some n,g⟩

end ElfDenotation.RehomeReferences
