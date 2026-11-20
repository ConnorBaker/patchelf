import RelocationChoice
namespace ElfDenotation.RelocationNames
-- The observation policy is intentionally an implicit module-wide parameter.
set_option linter.concreteInstances false
variable [QueryPolicy]
open Growth LocalRoles RoleCore RuntimeSymbolBindings SymbolRunpathChoice
open NameOnly.RuntimeCore SingleSourceNewText TypedRelocations

omit [QueryPolicy] in
theorem capture_view (v : RuntimeRoles.View src) : RuntimeRoles.capture src = .ok v := by
  cases v with
  | mk o h programs entries main plt hh hp hd hr =>
    simp only [RuntimeRoles.capture,SharedLoadGeometry.attach_ok _ hh,Bind.bind,Except.bind,
      SharedLoadGeometry.attach_ok _ hp,SharedLoadGeometry.attach_ok _ hd,
      SharedLoadGeometry.attach_ok _ hr,Pure.pure,Except.pure]

theorem prepare_plan (p : Plan src) : prepare src = .ok p := by
  simp only [prepare,capture_view p.roles,Bind.bind,Except.bind,dite_eq_left p.profile,
    SharedLoadGeometry.attach_ok _ p.inputRead,SharedLoadGeometry.attach_ok _ p.symbolsRead,
    SharedLoadGeometry.attach_ok _ p.mainRead,SharedLoadGeometry.attach_ok _ p.pltRead,
    Pure.pure,Except.pure]

omit [QueryPolicy] in
theorem stored_success (c : Context src) (ready : StoredReady c text) :
    ∃ r, SymbolRunpathChoice.stored c text = .ok r := by
  obtain ⟨⟨b,n,got,i,source,room,name⟩,ok⟩ := ready
  obtain ⟨p,prepared⟩ := PoolSlot.prepare_success source room i name
  simp only [SymbolRunpathChoice.stored,SharedLoadGeometry.attach_ok _ prepared,
    Bind.bind,Except.bind,dite_eq_left ok,Pure.pure,Except.pure]
  exact ⟨_,rfl⟩

omit [QueryPolicy] in
theorem fresh_success (c : Context src) (ready : FreshReady c text) :
    ∃ r, SymbolRunpathChoice.fresh c text = .ok r := by
  obtain ⟨o,h,programs,payload,owner,last,hh,hp,hd,ho,g,ok⟩ := ready
  have built := run_realize hh hp hd ho g
  simp only [SymbolRunpathChoice.fresh,SharedLoadGeometry.attach_ok _ built,Bind.bind,Except.bind]
  have good : SymbolRunpathChoice.clear c (freshWrites c.runtime (realize hh hp hd ho g).old.pool text) = true := ok
  rw [dite_eq_left good]
  exact ⟨_,rfl⟩

/-- Source readers, original writer resources, and the particular branch's
observed relocation/name footprints. No output or checker success is a field. -/
structure Ready (src : Buffer) (text : Text) where
  plan : Plan src
  context : Context src
  alternatives : (StoredReady context text ∧ clear plan (storedRanges plan) = true) ∨
    (FreshReady context text ∧ clear plan (freshRanges plan text) = true)

theorem set_success (ready : Ready src text) :
    ∃ r, RelocationNames.set src text = .ok r := by
  rcases ready with ⟨p,c,alternatives⟩
  simp only [RelocationNames.set,prepare_plan p,SymbolRunpathChoice.capture_source c,Bind.bind,Except.bind]
  cases st : (if clear p (storedRanges p) then SymbolRunpathChoice.stored c text
      else .error "stored RUNPATH overlaps relocation/name observation") with
  | ok r => exact ⟨r,rfl⟩
  | error err =>
    rcases alternatives with ⟨ready,checked⟩ | ⟨ready,checked⟩
    · obtain ⟨r,run⟩ := stored_success c ready
      simp only [checked,↓reduceIte,run] at st
      contradiction
    · obtain ⟨r,run⟩ := fresh_success c ready
      simp only [checked,↓reduceIte,run]
      exact ⟨r,rfl⟩
end ElfDenotation.RelocationNames
