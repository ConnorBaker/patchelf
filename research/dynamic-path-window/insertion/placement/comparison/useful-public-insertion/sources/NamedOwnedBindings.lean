import NamedSectionAssociation
import NamedVersionBinding
namespace ElfDenotation.NamedSectionTable
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore NameOnly.RuntimeCore
open SectionVersions SharedDocument ScheduleAudit ScheduleMaterialization TypedGapInsertion UsefulConstruction
open SharedSectionFormat

theorem owned (before : DirectBoundary.Boundary source) (s : ProgramSchedule source.size)
    (separated : UsefulSuccess.noSectionOverlap before.image = true)
    (res : AssociationResources source s d p) :
    ownedBindings sectionOwners (s.emit source) (ownedRows before d p) before.image.sections.names
      p.address p.offset p.size = .ok before.image.sections.bindings := by
  obtain ⟨table,_,rowsEq,namesEq,sourceOwned⟩ := source_owned_table before
  rw [rowsEq,namesEq] at sourceOwned
  obtain ⟨dynamic,pool,rest,oldResolve,_,_,_,other,bindingEq,compatible⟩ :=
    ownedBindings_observed _ sourceOwned
  obtain ⟨sd,sp,di,dr,actual,_,_,_,_,pi,_⟩ := source_associated_facts before
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj (actual.symm.trans oldResolve))
  change sd.index = dynamicIndex before at di
  have poolEq : sp.index = poolIndex before := pi.trans (congrArg (fun row => field row .link) dr)
  rw [di,poolEq] at bindingEq
  have registry : (sectionOwners.filter fun owner => owner.role != .dynamic && owner.role != .pool) =
      [versionOwner] := rfl
  rw [registry] at other
  have relation := List.mapM_eq_ok_iff_forall₂.mp other
  cases relation with
  | cons observed tail =>
    cases tail
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at bindingEq
    have poolMem : (⟨poolIndex before,.pool⟩ : Binding) ∈ before.image.sections.bindings := by rw [bindingEq]; simp
    obtain ⟨canonical,canOk,_,_,_,_,_,_,_,_⟩ := source_canonical_pool before
    have canonicalEq := source_pool_binding_index_of_nonoverlap separated canOk _ poolMem rfl
    have functional (b : Binding) (mem : b ∈ before.image.sections.bindings) (role : b.role = .pool) :
        b.index = poolIndex before :=
      (source_pool_binding_index_of_nonoverlap separated canOk _ mem role).trans canonicalEq.symm
    obtain ⟨oldPool,lookup,resolved,checked⟩ := resolve before s res
    have dp : dynamicIndex before ≠ poolIndex before := by
      have dynMem : (⟨dynamicIndex before,.dynamic⟩ : Binding) ∈ before.image.sections.bindings := by rw [bindingEq]; simp
      intro eq
      have := (compatible _ dynMem _ poolMem).1 eq
      contradiction
    have getter : (ownedRows before d p)[poolIndex before]? = some (atLocation oldPool p) := by
      have get := List.getElem?_eq_some_iff.mp lookup
      rw [ownedRows,get_placedRows _ _ get.1]
      simp [placedRow,Ne.symm dp,get.2]
    have ⟨restOk,allOk⟩ := version_bindings observed bindingEq compatible functional
      (by simp [ProgramSchedule.emit,eagerBuffer_eq] : (s.emit source).size = source.size) getter checked
    have offsetFit : p.offset < 2^64 := by have := res.poolWord; have := res.poolPositive; omega
    obtain ⟨address,offset,size⟩ := at_coordinates oldPool p res.poolAddress offsetFit res.poolSize
    unfold ownedBindings
    rw [resolved]
    simp only [Bind.bind,Except.bind,address,offset,size,beq_self_eq_true,Bool.true_and,
      require,↓reduceIte,Pure.pure,Except.pure,registry,List.mapM_cons,List.mapM_nil,restOk,
      List.flatten_cons,List.flatten_nil,List.append_nil,←bindingEq,allOk]
end ElfDenotation.NamedSectionTable
