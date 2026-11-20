import Sources
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
namespace Patchelf.Research
private theorem markOk {a : α} (h : x = .ok a) : marked x = .ok ⟨a,h⟩ := by cases h; rfl
private theorem demandOk [Decidable p] (h : p) (why : String) : Soname.demand p why = .ok ⟨h⟩ := by simp [Soname.demand,h]

theorem linked_eq {v src ws text vr r} (passed : Soname.qualifyProjection v src ws (sonameRequest · text) id vr = .ok r) :
    SonameVerdef.Linked.oldQualify src v ws vr = SonameVerdef.Linked.qualify src v ws vr r := by
  obtain ⟨f⟩ := Soname.facts passed
  simp only [SonameVerdef.Linked.oldQualify,SonameVerdef.Linked.qualify,
    markOk f.identified,demandOk (And.intro rfl rfl),demandOk r.frame,
    bind,Except.bind,pure,Except.pure]

theorem rel_eq {v src ws text vr r} (passed : Soname.qualifyProjection v src ws (sonameRequest · text) id vr = .ok r) :
    Soname.oldQualifyRelocations v src ws vr = Soname.qualifyRelocations v src ws vr r := by
  obtain ⟨f⟩ := Soname.facts passed
  have mode : (v.i386Pages src).isNone = true := by rw [r.sourceDirect]; rfl
  simp only [Soname.oldQualifyRelocations,Soname.qualifyRelocations,
    markOk f.identified,demandOk (And.intro rfl rfl),demandOk r.frame,demandOk mode,
    bind,Except.bind,pure,Except.pure]
  rfl

theorem runtime_eq {v src ws text vr r} (passed : Soname.qualifyProjection v src ws (sonameRequest · text) id vr = .ok r) (extent) :
    SonameVerdef.Runtime.oldQualify extent src v ws vr = SonameVerdef.Runtime.qualify extent src v ws vr r := by
  obtain ⟨f⟩ := Soname.facts passed
  have mode : (v.i386Pages src).isNone = true := by rw [r.sourceDirect]; rfl
  have srcRole : ∃ role, v.directStringRole src Soname.originError Soname.coordinate Soname.missing = .ok role := by
    have used := r.source
    cases h : v.directStringRole src Soname.originError Soname.coordinate Soname.missing with
    | ok x => exact ⟨_,rfl⟩
    | error e =>
      rw [View.stringRoles,r.sourceDirect] at used
      cases hs : v.dynamicStrings src <;>
        simp [runtimeStrings,r.sourceDirect,Soname.originError,Soname.coordinate,Soname.missing,hs,
          bind,Except.bind,pure,Except.pure] at h used
      simp [h] at used
  obtain ⟨role,hr⟩ := srcRole
  have rs : role.rows = f.old := by
    have h := hr
    simp only [View.directStringRole,f.ix,f.region,f.pos,need,beq_self_eq_true,ite_true,f.rows,
      bind,Except.bind,pure,Except.pure] at h
    repeat' split at h <;> try contradiction
    cases h; rfl
  obtain ⟨ident,i,ix,bound,tab,reg,pos,olds,hrows,⟨newRows,newRead⟩,qual,actual,pv,pl,pa,ps,pb⟩ := f
  dsimp only at rs actual
  subst olds
  subst newRows
  simp only [SonameVerdef.Runtime.oldQualify,SonameVerdef.Runtime.qualify,markOk ident,
    demandOk (And.intro rfl rfl),demandOk r.frame,demandOk mode,markOk ix,demandOk bound,
    markOk reg,demandOk pos,markOk hrows,qual,markOk hr,bind,Except.bind,pure,Except.pure]
end Patchelf.Research
