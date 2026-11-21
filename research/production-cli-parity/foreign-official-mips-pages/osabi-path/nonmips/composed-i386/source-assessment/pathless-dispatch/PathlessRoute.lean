import DispatchNarrow
import NarrowNames
import Preparation
open Patchelf Elf ClassView StoredNeeded I386Image
namespace PoolAppend
set_option smartUnfolding false
set_option maxHeartbeats 900000
private theorem storedMiss (bad : StoredRunpath.read src=.error why) :
    StoredRunpath.setWithCapacity v src text=.error why ∧ StoredRunpath.samePath src text=false := by
  have prep : StoredRunpath.prepare v src text=.error why := by
    unfold StoredRunpath.prepare
    rw [bad]; rfl
  have cap : StoredRunpath.capacityPlan src=.error why := by
    unfold StoredRunpath.capacityPlan
    split <;> rename_i h
    · cases bad.symm.trans h; rfl
    · cases bad.symm.trans h
  have cs : StoredRunpath.capacitySource src=.error why := by
    unfold StoredRunpath.capacitySource
    rw [cap]; rfl
  constructor
  · unfold StoredRunpath.setWithCapacity StoredRunpath.set
    simp only [prep,cs,bind,Except.bind]
  · unfold StoredRunpath.samePath StoredRunpath.observe
    rw [bad]; rfl

theorem set_pathless (seen : view src=.ok v) (narrow : v.format.wide=false)
    (strings : v.dynamicStrings src=.ok refs)
    (pathless : refs.any (fun (k,_) => k==15 || k==29)=false) (force : Bool) :
    setClassPath src text force none page false =
      insertDynamicString src text (if force then 15 else 29) false none page false := by
  obtain ⟨why,miss⟩ := StoredRunpath.read_narrow seen narrow
  obtain ⟨cap,same⟩ := storedMiss (v:=v) (text:=text) miss
  unfold setClassPath
  cases force <;> simp [seen,strings,pathless,cap,same,insertPath,bind,Except.bind,pure,Except.pure]

theorem Prepared.dispatch (o : Source staged text) (q : Prepared o tag page) (force : Bool) :
    setClassPath staged text force none page false =
      insertDynamicString staged text (if force then 15 else 29) false none page false :=
  set_pathless o.viewRead q.profile.1 q.reference q.profile.2.2.2.2.2.1 force

theorem names_of_narrow (seen : view src=.ok v) (narrow : v.format.wide=false) :
    pathNameSource src=.ok none :=
  ModeCommand.names_none ((Fields.Columns.identify_prefix (by decide)).trans
    (StoredRunpath.formatOfView seen)) narrow

theorem names_of_class (seen : view src=.ok v) (class_ : src[4]?=some 1) :
    pathNameSource src=.ok none := by
  apply names_of_narrow seen
  have h := StoredRunpath.formatOfView seen
  unfold identify at h
  simp only [class_,bind,Except.bind,pure,Except.pure] at h
  repeat' split at h
  all_goals first | contradiction | exact (congrArg Format.wide (Except.ok.inj h)).symm
end PoolAppend
#print axioms PoolAppend.Prepared.dispatch
#print axioms PoolAppend.names_of_class
