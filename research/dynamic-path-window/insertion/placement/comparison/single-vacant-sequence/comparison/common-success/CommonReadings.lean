import ReflectAppend
namespace ElfDenotation.PackagingAppend
open Growth LocalRoles RoleCore RelocationNames TypedRelocations
local instance : QueryPolicy := aarch64Names

theorem geometry_of_names (h : RelocationNames.observe src = .ok value) :
    ∃ g, geometry src = .ok g := by
  cases hc : RuntimeRoles.capture src with
  | error e => simp [RelocationNames.observe,hc,Bind.bind,Except.bind] at h
  | ok roles => exact ⟨(roleGeometry roles.main,roleGeometry roles.plt),by simp [geometry,hc,Bind.bind,Except.bind,Pure.pure,Except.pure]⟩

theorem geometry_of_eager (h : EagerVersym.observe src = .ok value) :
    ∃ g, geometry src = .ok g := by
  cases hc : RuntimeRoles.capture src with
  | error e => simp [EagerVersym.observe,hc,Bind.bind,Except.bind] at h
  | ok roles => exact ⟨(roleGeometry roles.main,roleGeometry roles.plt),by simp [geometry,hc,Bind.bind,Except.bind,Pure.pure,Except.pure]⟩

def Successful (src : Buffer) : Prop :=
  (∃ p,SymbolRunpathChoice.observe src=.ok p) ∧ (∃ g,geometry src=.ok g) ∧
  (∃ n,RelocationNames.observe src=.ok n) ∧ (∃ v,PackageVersions.observe src=.ok v) ∧
  (∃ i,EagerVersym.observe src=.ok i)

theorem result_success (r : Result src text) :
    Successful src ∧ Successful r.middle ∧ Successful r.output := by
  obtain ⟨a,b,hs,hm⟩ := r.effect
  obtain ⟨_,n,hn,hmn⟩ := r.middleRoles
  obtain ⟨_,no,hno,ho⟩ := r.finalRoles
  obtain ⟨v,hv,hmv,hov⟩ := r.versions
  obtain ⟨i,hi,hmi,hoi⟩ := r.indices
  exact ⟨⟨⟨_,hs⟩,geometry_of_names hn,⟨_,hn⟩,⟨_,hv⟩,⟨_,hi⟩⟩,
    ⟨⟨⟨_,hm⟩,geometry_of_names hmn,⟨_,hmn⟩,⟨_,hmv⟩,⟨_,hmi⟩⟩,
     ⟨⟨_,r.restored.trans hs⟩,geometry_of_names ho,⟨_,ho⟩,⟨_,hov⟩,⟨_,hoi⟩⟩⟩⟩

def CommonSuccess (left right : Buffer) : Prop :=
  (∃ p,SymbolRunpathChoice.observe left=.ok p ∧ SymbolRunpathChoice.observe right=.ok p) ∧
  (∃ g,geometry left=.ok g ∧ geometry right=.ok g) ∧
  (∃ n,RelocationNames.observe left=.ok n ∧ RelocationNames.observe right=.ok n) ∧
  (∃ v,PackageVersions.observe left=.ok v ∧ PackageVersions.observe right=.ok v) ∧
  (∃ i,EagerVersym.observe left=.ok i ∧ EagerVersym.observe right=.ok i)

private theorem common_of_equal (s : Successful left) (h : readings left=readings right) :
    CommonSuccess left right := by
  obtain ⟨⟨p,hp⟩,⟨g,hg⟩,⟨n,hn⟩,⟨v,hv⟩,⟨i,hi⟩⟩ := s
  simp only [readings,Prod.mk.injEq] at h
  obtain ⟨ep,eg,en,ev,ei⟩ := h
  exact ⟨⟨p,hp,ep.symm.trans hp⟩,⟨g,hg,eg.symm.trans hg⟩,
    ⟨n,hn,en.symm.trans hn⟩,⟨v,hv,ev.symm.trans hv⟩,⟨i,hi,ei.symm.trans hi⟩⟩

theorem common_success (r : Result src text) (old : AdaptivePackagingRunpath.Result src text) :
    Successful src ∧ CommonSuccess r.middle old.middle ∧ CommonSuccess r.output old.output := by
  obtain ⟨hs,hm,ho⟩ := result_success r
  obtain ⟨em,eo⟩ := readings_agree r old
  exact ⟨hs,common_of_equal hm em,common_of_equal ho eo⟩

end ElfDenotation.PackagingAppend
