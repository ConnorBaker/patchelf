import OwnedSectionLaws
import SourceWire
import DirectMetadata
import SourceFootprints
import WPSuccess
namespace ElfDenotation.UsefulConstruction
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles SharedFormat
open NameOnly.RuntimeCore SectionVersions SharedDocument
open Std.WP Lean.Order
set_option experimental.vcgen true
set_option backward.isDefEq.respectTransparency false

private theorem require_ok (condition : Bool) (message : String) (value : PUnit) :
    (require condition message : Except String PUnit) = .ok value ↔ condition = true := by
  cases condition <;> cases value <;> simp [require,Pure.pure,Except.pure]

theorem source_owned_table (before : DirectBoundary.Boundary source) :
    ∃ table : Table source before.image.order before.image.header,
      readTable source before.image.order before.image.header = .ok table ∧
      table.rows = before.image.sections.rows ∧ table.names = before.image.sections.names ∧
      SharedSectionFormat.ownedBindings sectionOwners source table.rows table.names
        before.image.dynamic.pool.address before.image.dynamic.pool.offset before.image.dynamic.pool.size =
          .ok before.image.sections.bindings := by
  have spec : Triple (SharedSectionFormat.decodeOwnedWith sectionOwners source before.image.order
      before.image.header before.image.dynamic.pool.address before.image.dynamic.pool.offset before.image.dynamic.pool.size)
      True (fun payload => ∃ table : Table source before.image.order before.image.header,
        readTable source before.image.order before.image.header = .ok table ∧
        table.rows = payload.rows ∧ table.names = payload.names ∧
        SharedSectionFormat.ownedBindings sectionOwners source table.rows table.names
          before.image.dynamic.pool.address before.image.dynamic.pool.offset before.image.dynamic.pool.size =
            .ok payload.bindings) (fun _ => True) := by
    vcgen [SharedSectionFormat.decodeOwnedWith]
    aesop
  exact spec.post_of_ok trivial (source_row_stages before).2.2

theorem forall_ok {x : Except ε α} {P : Prop} {Q : α → Prop} {E : ε → Prop}
    (spec : Triple x P Q E) (pre : P) : ∀ value, x = .ok value → Q value := by
  intro value observed
  exact spec.post_of_ok pre observed

theorem ownedBindings_observed (bindings : List SharedSectionFormat.Binding)
    (observed : SharedSectionFormat.ownedBindings registry source rows names address offset size = .ok bindings) :
    ∃ dynamic pool rest,
      AssociatedDynamic.resolve source rows = .ok (dynamic,pool) ∧
      field pool.row .address = address ∧ field pool.row .offset = offset ∧ field pool.row .fileSize = size ∧
      (registry.filter fun owner => owner.role != .dynamic && owner.role != .pool).mapM
        (SharedSectionFormat.ownerBindings source rows names) = .ok rest ∧
      bindings = [⟨dynamic.index,.dynamic⟩,⟨pool.index,.pool⟩] ++ rest.flatten ∧
      SharedSectionFormat.Compatible rows bindings := by
  revert bindings
  refine forall_ok (P := True) (E := fun _ => True) ?_ trivial
  vcgen [SharedSectionFormat.ownedBindings]
  rename_i resolveEq ignored poolEq restEq compatible
  have triple : field pool.row .address = address ∧ field pool.row .offset = offset ∧
      field pool.row .fileSize = size := by
    unfold require at poolEq
    split at poolEq
    · simpa only [Bool.and_eq_true,beq_iff_eq,and_assoc] using (by assumption :
        (field pool.row .address == address && field pool.row .offset == offset &&
          field pool.row .fileSize == size) = true)
    · cases poolEq
  exact ⟨dynamic,pool,rest,resolveEq,triple.1,triple.2.1,triple.2.2,restEq,rfl,
    SharedSectionFormat.compatible?_iff.mp compatible⟩

theorem resolve_observed {dynamic pool : Editor.Selection}
    (observed : AssociatedDynamic.resolve source rows = .ok (dynamic,pool)) :
    (rows.zipIdx.filter fun item => field item.1 .kind == 6) = [(dynamic.row,dynamic.index)] ∧
      rows[pool.index]? = some pool.row ∧ pool.index = field dynamic.row .link ∧
      checkPool source pool.row = .ok () ∧ source.byte (field pool.row .offset) = 0 ∧
      0 < field dynamic.row .fileSize ∧ field dynamic.row .offset+field dynamic.row .fileSize ≤ source.size ∧
      field dynamic.row .offset+field dynamic.row .fileSize ≤ 2^64 ∧
      field dynamic.row .fileSize%16 = 0 ∧ field dynamic.row .entrySize = 16 := by
  have spec : Triple (AssociatedDynamic.resolve source rows) True (fun pair =>
      (rows.zipIdx.filter fun item => field item.1 .kind == 6) = [(pair.1.row,pair.1.index)] ∧
      rows[pair.2.index]? = some pair.2.row ∧ pair.2.index = field pair.1.row .link ∧
      checkPool source pair.2.row = .ok () ∧ source.byte (field pair.2.row .offset) = 0 ∧
      0 < field pair.1.row .fileSize ∧ field pair.1.row .offset+field pair.1.row .fileSize ≤ source.size ∧
      field pair.1.row .offset+field pair.1.row .fileSize ≤ 2^64 ∧
      field pair.1.row .fileSize%16 = 0 ∧ field pair.1.row .entrySize = 16) (fun _ => True) := by
    vcgen [AssociatedDynamic.resolve,OwnerCatalogue.linkedRow]
    all_goals simp_all [require_ok]
  exact spec.post_of_ok trivial observed

theorem checkPool_facts (checked : checkPool source row = .ok ()) :
    field row .kind = 3 ∧ 0 < field row .fileSize ∧
      field row .offset+field row .fileSize ≤ source.size ∧
      field row .offset+field row .fileSize ≤ 2^64 ∧
      source.byte (field row .offset+field row .fileSize-1) = 0 := by
  simpa [checkPool,require_ok,and_assoc] using checked

theorem source_canonical_pool (before : DirectBoundary.Boundary source) :
    ∃ pool : Editor.Selection,
      DirectMetadata.resolvedPool before.image = .ok pool ∧
      before.image.sections.rows[pool.index]? = some pool.row ∧
      field pool.row .kind = 3 ∧ 0 < before.image.dynamic.pool.size ∧
      field pool.row .address = before.image.dynamic.pool.address ∧
      field pool.row .offset = before.image.dynamic.pool.offset ∧
      field pool.row .fileSize = before.image.dynamic.pool.size ∧
      (⟨pool.index,.pool⟩ : SharedSectionFormat.Binding) ∈ before.image.sections.bindings ∧
      SharedSectionFormat.Compatible before.image.sections.rows before.image.sections.bindings := by
  obtain ⟨table,tableEq,rowsEq,namesEq,bindingsEq⟩ := source_owned_table before
  rw [rowsEq,namesEq] at bindingsEq
  obtain ⟨dynamic,pool,rest,resolveEq,addressEq,offsetEq,sizeEq,restEq,bindingEq,compatible⟩ :=
    ownedBindings_observed _ bindingsEq
  have facts := resolve_observed resolveEq
  have checked := checkPool_facts facts.2.2.2.1
  refine ⟨pool,?_,facts.2.1,checked.1,by omega,addressEq,offsetEq,sizeEq,?_,compatible⟩
  · unfold DirectMetadata.resolvedPool DirectMetadata.boundSelection
    rw [bindingEq]
    have dp : (SharedSectionFormat.SectionRole.dynamic == .pool) = false := by decide
    have pp : (SharedSectionFormat.SectionRole.pool == .pool) = true := by decide
    simp only [List.find?_cons,List.cons_append,List.nil_append,dp,pp]
    rw [facts.2.1]
    rfl
  · rw [bindingEq]; simp

theorem nonoverlap_pool_index_of_nonoverlap {before : DirectBoundary.Boundary source} {i j : Nat} {a b : Section}
    (separated : UsefulSuccess.noSectionOverlap before.image = true)
    (left : before.image.sections.rows[i]? = some a) (right : before.image.sections.rows[j]? = some b)
    (aKind : field a .kind = 3) (bKind : field b .kind = 3)
    (offset : field a .offset = field b .offset)
    (extent : field a .fileSize = field b .fileSize) (positive : 0 < field a .fileSize) : i = j := by
  have am : (a,i) ∈ before.image.sections.rows.zipIdx := by
    simpa only [List.mk_mem_zipIdx_iff_getElem?] using left
  have bm : (b,j) ∈ before.image.sections.rows.zipIdx := by
    simpa only [List.mk_mem_zipIdx_iff_getElem?] using right
  have pair := List.all_eq_true.mp (List.all_eq_true.mp separated (a,i) am) (b,j) bm
  simp only [UsefulSuccess.noSectionOverlap] at separated
  simp only [UsefulSuccess.fileBacked,aKind,bKind,UsefulSuccess.apart,offset,extent] at pair
  simp_all only [Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,decide_eq_true_eq]
  have truth : (3 != (0 : Nat) && 3 != 8 && decide True) = true := by decide
  rw [truth] at pair
  simp only [Bool.true_eq_false,or_false] at pair
  omega

theorem ownerBindings_pool_observed (owner : SharedSectionFormat.SectionOwner) (bindings : List SharedSectionFormat.Binding)
    (notPool : owner.role ≠ .pool)
    (observed : SharedSectionFormat.ownerBindings source rows names owner = .ok bindings) :
    ∀ binding ∈ bindings, binding.role = .pool →
      ∃ row, rows[binding.index]? = some row ∧ checkPool source row = .ok () := by
  revert bindings
  refine forall_ok (P := True) (E := fun _ => True) ?_ trivial
  vcgen [SharedSectionFormat.ownerBindings,OwnerCatalogue.linkedRow]
  all_goals simp_all
  aesop

theorem owned_pool_bindings
    (observed : SharedSectionFormat.ownedBindings registry source rows names address offset size = .ok bindings) :
    ∀ binding ∈ bindings, binding.role = .pool →
      ∃ row, rows[binding.index]? = some row ∧ checkPool source row = .ok () := by
  obtain ⟨dynamic,pool,rest,resolveEq,_,_,_,restEq,bindingEq,_⟩ := ownedBindings_observed _ observed
  have resolved := resolve_observed resolveEq
  rw [bindingEq]
  intro binding member role
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with ((rfl | rfl) | member)
  · cases role
  · exact ⟨pool.row,resolved.2.1,resolved.2.2.2.1⟩
  · obtain ⟨chunk,chunkMember,bindingMember⟩ := List.mem_flatten.mp member
    obtain ⟨i,bound,rfl⟩ := List.getElem_of_mem chunkMember
    have relation := List.forall₂_iff_get.mp (List.mapM_eq_ok_iff_forall₂.mp restEq)
    have inputBound : i < (registry.filter fun owner => owner.role != .dynamic && owner.role != .pool).length := by omega
    have success := relation.2 i inputBound bound
    simp only [List.get_eq_getElem] at success
    have ownerMember := List.mem_filter.mp (List.getElem_mem inputBound)
    have notPool : ((registry.filter fun owner => owner.role != .dynamic && owner.role != .pool)[i]).role ≠ .pool := by
      intro equal
      have both := ownerMember.2
      simp only [Bool.and_eq_true] at both
      have gate := both.2
      rw [equal,show (SharedSectionFormat.SectionRole.pool != .pool) = false from rfl] at gate
      cases gate
    exact ownerBindings_pool_observed _ _ notPool success binding bindingMember role

theorem source_pool_binding_index_of_nonoverlap {before : DirectBoundary.Boundary source} (separated : UsefulSuccess.noSectionOverlap before.image = true)
    (canonical : DirectMetadata.resolvedPool before.image = .ok pool)
    (binding : SharedSectionFormat.Binding) (member : binding ∈ before.image.sections.bindings)
    (role : binding.role = .pool) : binding.index = pool.index := by
  obtain ⟨actual,actualEq,getter,kind,positive,_,offset,size,canonicalMember,compatible⟩ := source_canonical_pool before
  have same := Except.ok.inj (actualEq.symm.trans canonical)
  subst actual
  obtain ⟨table,_,rowsEq,namesEq,bindingsEq⟩ := source_owned_table before
  rw [rowsEq,namesEq] at bindingsEq
  obtain ⟨row,rowEq,checked⟩ := owned_pool_bindings bindingsEq binding member role
  have coherent := (compatible binding member ⟨pool.index,.pool⟩ canonicalMember).2 role
  simp only [SharedSectionFormat.coordinates,rowEq,getter,Option.map_some,Option.some.injEq,Prod.mk.injEq] at coherent
  exact nonoverlap_pool_index_of_nonoverlap separated rowEq getter (checkPool_facts checked).1 kind
    coherent.2.1 coherent.2.2 (checkPool_facts checked).2.1
end ElfDenotation.UsefulConstruction
