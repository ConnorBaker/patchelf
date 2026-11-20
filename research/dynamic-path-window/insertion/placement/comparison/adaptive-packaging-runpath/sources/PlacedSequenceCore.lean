import PackagingRunpath
import PlacedRemovalDetails
import NormalPoolVersions
import NormalPoolEager
namespace ElfDenotation.PlacedSequence
open Growth LocalRoles RoleCore RuntimeSymbolBindings SymbolRunpathChoice RelocationNames
local instance : QueryPolicy := aarch64Names

def extra (p : RelocationNames.Plan src) (data : PackageVersions.Data) (writes : Ranges) :=
  RelocationNames.clear p writes &&
    (EagerVersym.permits p.roles writes && PackageVersions.safe p.input data writes)

structure Result (src : Buffer) (text : Text) where
  middle : Buffer
  output : Buffer
  effect : SymbolRunpathChoice.Effect src middle text
  restored : SymbolRunpathChoice.observe output = SymbolRunpathChoice.observe src
  middleRoles : RolePlacementOperations.Preserved src middle
  finalRoles : RolePlacementOperations.Preserved src output
  versions : PackagingRunpath.SameThree PackageVersions.observe src middle output
  indices : PackagingRunpath.SameThree EagerVersym.observe src middle output

theorem removal (p : RelocationNames.Plan src) (c : Context src)
    (r : PlacedSymbolChoice.Result c text (extra p data)) : RemovalSuccess r.target := by
  have checked := (Bool.and_eq_true_iff.mp r.checked).1
  have sourceLow := Except.ok.inj (c.inputRead.symm.trans r.plan.inputs.1)
  have mem : (slot c.runtime,16)∈PlacedPoolChoice.writes r.plan.payload r.plan.owner text r.plan.idx := by
    simp only [PlacedPoolChoice.writes,slot,sourceLow,List.mem_cons]
    exact Or.inr (Or.inl trivial)
  obtain ⟨physical,selected,span⟩ := r.removal_details
  exact appended_removal_of_effect p c r.effect r.index r.inputs r.frame checked mem physical selected span

theorem retained (p : RelocationNames.Plan src) (c : Context src)
    (source : PackageVersions.captureAt src p.input=.ok data)
    (r : PlacedSymbolChoice.Result c text (extra p data))
    (d : StableRemoval.Result r.target) (removed : StableRemoval.remove r.target=.ok d) :
    RolePlacementOperations.Preserved src r.target ∧ RolePlacementOperations.Preserved src d.target ∧
    PackagingRunpath.SameThree PackageVersions.observe src r.target d.target ∧
    PackagingRunpath.SameThree EagerVersym.observe src r.target d.target := by
  let w := PlacedPoolChoice.writes r.plan.payload r.plan.owner text r.plan.idx
  have checked := Bool.and_eq_true_iff.mp r.checked
  have eqInput := Except.ok.inj (c.inputRead.symm.trans p.inputRead)
  have read := r.inputs
  rw [eqInput] at read
  have sourceLow := Except.ok.inj (c.inputRead.symm.trans r.plan.inputs.1)
  have mem : (slot c.runtime,16)∈w := by
    simp only [w,PlacedPoolChoice.writes,slot,sourceLow,List.mem_cons]
    exact Or.inr (Or.inl trivial)
  obtain ⟨physical,selected,span⟩ := r.removal_details
  obtain ⟨actual,ran,geo,value,old,next⟩ := appended_removal_of_effect p c r.effect r.index r.inputs r.frame checked.1 mem physical selected span
  cases Except.ok.inj (ran.symm.trans removed)
  have middleGeometry := appended_geometry p r.index read checked.1 r.frame
  have reads := plan_frame p r.index read checked.1 r.frame
  obtain ⟨others,names,_,present⟩ := r.effect
  have low : CommonRemoval.remove r.target=.ok (CommonRemoval.realize physical) := by
    simp only [CommonRemoval.remove,selected,Functor.map,Except.map]
  have stable := StableRemoval.changed low present
  have actualFrame := (CommonRemoval.actual_frame physical r.inputs).symm
  cases Except.ok.inj (stable.symm.trans removed)
  rw [span,eqInput] at actualFrame
  have targetInput := actualFrame.2
  have memp : (slot p.input,16)∈w := by simpa only [eqInput] using mem
  have eager := (Bool.and_eq_true_iff.mp checked.2).1
  obtain ⟨ev,es,em⟩ := EagerVersym.plan_retains p r.index read checked.1 eager r.frame
  obtain ⟨fv,fs,fe⟩ := NormalRunpath.final_eager p r.index targetInput
    (geo.trans middleGeometry) eager (NormalRunpath.composed_frame r.frame actualFrame.1 memp)
  cases Except.ok.inj (es.symm.trans fs)
  refine ⟨⟨middleGeometry,value,reads.1.trans (reads.2.symm.trans old),old⟩,
    ⟨geo.trans middleGeometry,value,reads.1.trans (reads.2.symm.trans old),next⟩,?_,⟨ev,es,em,fe⟩⟩
  obtain ⟨_,vers⟩ := Bool.and_eq_true_iff.mp checked.2
  have mid := PackageVersions.capture_frame source vers r.frame r.index
  have cover : PackageVersions.Covered [(slot p.input,8)] w := by
    intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact ⟨(slot p.input,16),memp,Nat.le_refl _,by simp⟩
  have last := PackageVersions.capture_after_removal mid (PackageVersions.safe_mono cover vers) actualFrame.1
  have final : PackageVersions.captureAt (CommonRemoval.realize physical).target
      (CommonRemoval.updated (append p.input r.index))=.ok data := by
    unfold CommonRemoval.updated
    rw [PackageVersions.capture_retained,PackageVersions.capture_append_input]
    exact last
  refine ⟨(PackageVersions.pairMeaning PackageNeed.meaning data.1,
    PackageVersions.pairMeaning PackageDefinition.meaning data.2),?_,?_,?_⟩
  · simp [PackageVersions.observe,p.inputRead,source,Bind.bind,Except.bind,Pure.pure,Except.pure]
  · simp [PackageVersions.observe,read,mid,Bind.bind,Except.bind,Pure.pure,Except.pure]
  · simp [PackageVersions.observe,targetInput,final,Bind.bind,Except.bind,Pure.pure,Except.pure]

def finish (p : RelocationNames.Plan src) (c : Context src)
    (source : PackageVersions.captureAt src p.input=.ok data)
    (r : PlacedSymbolChoice.Result c text (extra p data))
    (d : StableRemoval.Result r.target) (removed : StableRemoval.remove r.target=.ok d) : Result src text :=
  let evidence := retained p c source r d removed
  ⟨r.target,d.target,r.effect,RehomeRemoval.restoration r.effect d.effect,
    evidence.1,evidence.2.1,evidence.2.2.1,evidence.2.2.2⟩

def run (src : Buffer) (text : Text) : Except String (Result src text) := do
  let p ← RelocationNames.prepare src
  let c ← SymbolRunpathChoice.capture src
  let data ← MonadAttach.attach (PackageVersions.captureAt src p.input)
  let r ← PlacedSymbolChoice.run c text (extra p data.val)
  let d ← MonadAttach.attach (StableRemoval.remove r.target)
  return finish p c data.property r d.val d.property

structure Ready (src : Buffer) (text : Text) where
  queries : RelocationNames.Plan src
  symbols : Context src
  data : PackageVersions.Data
  captured : PackageVersions.captureAt src queries.input=.ok data
  candidate : PlacedPoolChoice.Plan src text (PlacedSymbolChoice.guard symbols (extra queries data))

theorem useful (ready : Ready src text) : ∃ result, run src text=.ok result := by
  obtain ⟨p,c,data,captured,candidate⟩ := ready
  obtain ⟨r,built⟩ := PlacedSymbolChoice.useful candidate
  obtain ⟨d,removed,_⟩ := removal p c r
  simp only [run,RelocationNames.prepare_plan p,SymbolRunpathChoice.capture_source c,SharedLoadGeometry.attach_ok _ captured,built,
    SharedLoadGeometry.attach_ok _ removed,Bind.bind,Except.bind,Pure.pure,Except.pure]
  exact ⟨_,rfl⟩
end ElfDenotation.PlacedSequence
