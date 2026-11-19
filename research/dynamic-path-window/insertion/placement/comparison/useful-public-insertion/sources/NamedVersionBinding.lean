import NamedSectionTable
import OwnedSectionSource
namespace ElfDenotation.NamedSectionTable
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles SectionVersions SharedSectionFormat
open UsefulConstruction SharedDocument

private abbrev vr := catalogueRule versionOwner

private theorem select_versions (original : OwnerCatalogue.selected vr rows names = .ok choice)
    (kept : ∀ chosen, choice = some chosen →
      (placedRows rows di pi d p)[chosen.index]? = some chosen.row) :
    OwnerCatalogue.selected vr (placedRows rows di pi d p) names = .ok choice := by
  have same : OwnerCatalogue.candidates vr (placedRows rows di pi d p) names =
      OwnerCatalogue.candidates vr rows names := by
    change Editor.namedIndices _ _ _ = Editor.namedIndices _ _ _
    simp [Editor.namedIndices,placedRows]
  unfold OwnerCatalogue.selected at original ⊢
  rw [same]
  cases cs : OwnerCatalogue.candidates vr rows names with
  | nil => simpa only [cs] using original
  | cons idx tail =>
    cases tail with
    | cons j js => simp [cs,throw] at original
    | nil =>
      cases row : rows[idx]? with
      | none => simp [cs,row,throw] at original
      | some r =>
        have old : some (⟨idx,r⟩ : Editor.Selection) = choice := by simpa [cs,row,Pure.pure,Except.pure] using original
        rw [←old]
        simp [kept ⟨idx,r⟩ old.symm,Pure.pure,Except.pure]

private theorem version_get (selected : OwnerCatalogue.selected vr rows names = .ok (some chosen)) :
    rows[chosen.index]? = some chosen.row := by
  unfold OwnerCatalogue.selected at selected
  split at selected <;> try contradiction
  · simp [vr,catalogueRule,versionOwner,OwnerCatalogue.need,Pure.pure,Except.pure] at selected
  · split at selected <;> try contradiction
    cases selected
    assumption

private theorem version_observed
    (selected : OwnerCatalogue.selected vr rows names = .ok (some chosen))
    (found : ownerBindings source rows names versionOwner = .ok tail) :
    checkOwner source versionOwner chosen.row = .ok () ∧
    tail = [⟨chosen.index,.versions⟩,⟨field chosen.row .link,.pool⟩] := by
  unfold ownerBindings at found
  rw [selected] at found
  dsimp only [Bind.bind,Except.bind] at found
  cases check : checkOwner source versionOwner chosen.row with
  | error _ => rw [check] at found; cases found
  | ok checkUnit =>
    cases checkUnit
    refine ⟨rfl,?_⟩
    simp only [check,show versionOwner.linkedPool = some .pool from rfl] at found
    cases link : OwnerCatalogue.linkedRow rows chosen.row with
    | error _ => rw [link] at found; cases found
    | ok r =>
      rw [link] at found
      dsimp only [Bind.bind,Except.bind] at found
      cases check' : checkPool source r with
      | error _ => rw [check'] at found; cases found
      | ok u =>
        cases u
        rw [check'] at found
        exact (Except.ok.inj found).symm

/-- Source role coherence and one numeric STRTAB owner carry optional version binding
and role compatibility across the move, including the absent-version case. -/
theorem version_bindings
    (old : ownerBindings source rows names versionOwner = .ok tail)
    (bindings : bs = [⟨di,.dynamic⟩,⟨pi,.pool⟩] ++ tail)
    (coherent : Compatible rows bs)
    (canonical : ∀ b ∈ bs, b.role = .pool → b.index = pi)
    (lengths : target.size = source.size)
    (pool : (placedRows rows di pi d p)[pi]? = some freshPool)
    (poolOk : checkPool target freshPool = .ok ()) :
    ownerBindings target (placedRows rows di pi d p) names versionOwner = .ok tail ∧
      compatible? (placedRows rows di pi d p) bs = true := by
  have dmem : (⟨di,.dynamic⟩ : Binding) ∈ bs := by rw [bindings]; simp
  have pmem : (⟨pi,.pool⟩ : Binding) ∈ bs := by rw [bindings]; simp
  have compatibleOf (functional : ∀ a ∈ bs, ∀ b ∈ bs, a.role = b.role → a.index = b.index) :
      compatible? (placedRows rows di pi d p) bs = true := by
    apply compatible?_iff.mpr
    intro a ha b hb
    exact ⟨(coherent a ha b hb).1,fun h => congrArg _ (functional a ha b hb h)⟩
  cases sel : OwnerCatalogue.selected vr rows names with
  | error e =>
    simp only [ownerBindings,sel,Bind.bind,Except.bind] at old
    contradiction
  | ok choice =>
    cases choice with
    | none =>
      have newSel := select_versions (di:=di) (pi:=pi) (d:=d) (p:=p) sel (by simp)
      have empty : tail = [] := (Except.ok.inj (by simpa only [ownerBindings,show catalogueRule versionOwner = vr from rfl,sel,Bind.bind,Except.bind,Pure.pure,Except.pure] using old)).symm
      subst tail
      constructor
      · simp [ownerBindings,show catalogueRule versionOwner = vr from rfl,newSel,Bind.bind,Except.bind,Pure.pure,Except.pure]
      · apply compatibleOf
        simp [bindings]
    | some chosen =>
      obtain ⟨check,record⟩ := version_observed sel old
      have vmem : (⟨chosen.index,.versions⟩ : Binding) ∈ bs := by rw [bindings,record]; simp
      have lmem : (⟨field chosen.row .link,.pool⟩ : Binding) ∈ bs := by rw [bindings,record]; simp
      have link : field chosen.row .link = pi := canonical _ lmem rfl
      have nd : chosen.index ≠ di := fun h => by have := (coherent _ vmem _ dmem).1 h; contradiction
      have np : chosen.index ≠ pi := fun h => by have := (coherent _ vmem _ pmem).1 h; contradiction
      have get := List.getElem?_eq_some_iff.mp (version_get sel)
      have kept : (placedRows rows di pi d p)[chosen.index]? = some chosen.row := by
        rw [get_placedRows _ _ get.1]
        simp [placedRow,nd,np,get.2]
      have newSel := select_versions sel (by intro q h; cases h; exact kept)
      have check' : checkOwner target versionOwner chosen.row = .ok () := by
        simpa [checkOwner,OwnerCatalogue.checkSection,versionOwner,catalogueRule,lengths,show (SectionRole.versions == .pool) = false from rfl] using check
      have linked : OwnerCatalogue.linkedRow (placedRows rows di pi d p) chosen.row = .ok freshPool := by
        simp only [OwnerCatalogue.linkedRow,link,pool]
      constructor
      · rw [record]
        simp only [ownerBindings,show catalogueRule versionOwner = vr from rfl,newSel,
          Bind.bind,Except.bind,check',show versionOwner.linkedPool = some .pool from rfl,linked,poolOk,
          Pure.pure,Except.pure,show versionOwner.role = .versions from rfl]
      · apply compatibleOf
        simp [bindings,record,link]
end ElfDenotation.NamedSectionTable
