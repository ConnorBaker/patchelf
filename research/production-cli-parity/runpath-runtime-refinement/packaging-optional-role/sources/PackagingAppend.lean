import AppendEager
import EagerRehomeSequence
import PlacedRemovalDetails
import PackageVersionContraction
namespace ElfDenotation.PackagingAppend
open Growth LocalRoles RoleCore RuntimeSymbolBindings SymbolRunpathChoice RelocationNames
local instance : QueryPolicy := aarch64Names

def SameThree (observe : Buffer → Except String α) (src middle output : Buffer) : Prop :=
  ∃ v, observe src=.ok v ∧ observe middle=.ok v ∧ observe output=.ok v

def extra (p : RelocationNames.Plan src) (data : PackageVersions.Data) (writes : Ranges) :=
  RelocationNames.clear p writes &&
    (EagerVersym.permits p.roles writes && PackageVersions.safe p.input data writes)

structure Result (src : Buffer) (text : Text) where
  policy : String
  middle : Buffer
  output : Buffer
  effect : SymbolRunpathChoice.Effect src middle text
  restored : SymbolRunpathChoice.observe output = SymbolRunpathChoice.observe src
  middleRoles : RolePlacementOperations.Preserved src middle
  finalRoles : RolePlacementOperations.Preserved src output
  versions : SameThree PackageVersions.observe src middle output
  indices : SameThree EagerVersym.observe src middle output
  runtimeBytes : SameThree RoleGeometry.contents src middle output

/-- A stored or vacant-span realization supplies the same append and removal laws. -/
structure Insertion (p : RelocationNames.Plan src) (c : Context src) (data : PackageVersions.Data) (text : Text) where
  target : Buffer
  policy : String
  effect : SymbolRunpathChoice.Effect src target text
  support : ∃ (idx : Fin (256^8)) (writes : Ranges),
    readInput target=.ok (append c.runtime idx) ∧ Framed src target writes ∧
    extra p data writes=true ∧ (slot c.runtime,16) ∈ writes ∧
    ∃ physical : CommonRemoval.Plan target, CommonRemoval.qualify target=.ok physical ∧
      physical.writes=[(slot c.runtime,8)]

def choose (p : RelocationNames.Plan src) (c : Context src) (data : PackageVersions.Data)
    (text : Text) : Except String (Insertion p c data text) := do
  let w := storedWrites c.runtime
  let stored := if h : extra p data w then
    (MonadAttach.attach (SymbolRunpathChoice.stored c text)).map fun q =>
      { target := q.val.target, policy := "stored/fixed-tail", effect := q.val.effect, support := by
          obtain ⟨idx,frame,read⟩ := stored_framed c q.property
          exact ⟨idx,w,read,frame,h,by simp [w,storedWrites],AppendedRemoval.stored_result_details c q.property⟩ : Insertion p c data text }
    else .error "stored span conflicts"
  match stored with
  | .ok r => return r
  | .error _ =>
    let r ← PlacedSymbolChoice.run c text (extra p data)
    let policy := if r.plan.idx = SingleSourceNewText.poolIndex r.plan.payload.pool text then
      "stored/fixed-tail" else "compatible interior"
    return ⟨r.target,policy,r.effect,by
      have eq := Except.ok.inj (c.inputRead.symm.trans r.plan.inputs.1)
      exact ⟨r.index,_,r.inputs,r.frame,r.checked,by simp [PlacedPoolChoice.writes,slot,eq],r.removal_details⟩⟩

theorem sequenceRead (p : RelocationNames.Plan src) (c : Context src)
    (source : PackageVersions.captureAt src p.input=.ok data)
    (r : Insertion p c data text) :
    ∃ d, StableRemoval.remove r.target=.ok d ∧
      RolePlacementOperations.Preserved src r.target ∧ RolePlacementOperations.Preserved src d.target ∧
      SameThree PackageVersions.observe src r.target d.target ∧ SameThree EagerVersym.observe src r.target d.target ∧
      RoleGeometry.InputOrders src r.target d.target := by
  obtain ⟨idx,w,inputs,fr,guard,mem,physical,selected,span⟩ := r.support
  have checked := Bool.and_eq_true_iff.mp guard
  have eqInput := Except.ok.inj (c.inputRead.symm.trans p.inputRead)
  have read := inputs
  rw [eqInput] at read
  obtain ⟨actual,ran,geo,value,old,next⟩ := appended_removal_of_effect p c r.effect idx inputs fr checked.1 mem physical selected span
  refine ⟨actual,ran,?_⟩
  have middleGeometry := appended_geometry p idx read checked.1 fr
  have reads := plan_frame p idx read checked.1 fr
  obtain ⟨others,names,_,present⟩ := r.effect
  have low : CommonRemoval.remove r.target=.ok (CommonRemoval.realize physical) := by
    simp only [CommonRemoval.remove,selected,Functor.map,Except.map]
  have stable := StableRemoval.changed low present
  have actualFrame := (CommonRemoval.actual_frame physical inputs).symm
  cases Except.ok.inj (stable.symm.trans ran)
  rw [span,eqInput] at actualFrame
  have targetInput := actualFrame.2
  have memp : (slot p.input,16)∈w := by simpa only [eqInput] using mem
  have eager := (Bool.and_eq_true_iff.mp checked.2).1
  obtain ⟨ev,es,em⟩ := EagerVersym.plan_retains p idx read checked.1 eager fr
  obtain ⟨fv,fs,fe⟩ := AppendEager.final_eager p idx targetInput
    (geo.trans middleGeometry) eager (AppendEager.composed_frame fr actualFrame.1 memp)
  cases Except.ok.inj (es.symm.trans fs)
  have orders : RoleGeometry.InputOrders src r.target (CommonRemoval.realize physical).target :=
    ⟨p.input,append p.input idx,CommonRemoval.updated (append p.input idx),
      p.inputRead,read,targetInput,rfl,rfl⟩
  refine ⟨⟨middleGeometry,value,reads.1.trans (reads.2.symm.trans old),old⟩,
    ⟨geo.trans middleGeometry,value,reads.1.trans (reads.2.symm.trans old),next⟩,?_,⟨ev,es,em,fe⟩,orders⟩
  obtain ⟨_,vers⟩ := Bool.and_eq_true_iff.mp checked.2
  have mid := PackageVersions.capture_frame source vers fr idx
  have cover : PackageVersions.Covered [(slot p.input,8)] w := by
    intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact ⟨(slot p.input,16),memp,Nat.le_refl _,by simp⟩
  have last := PackageVersions.capture_after_removal mid (PackageVersions.safe_mono cover vers) actualFrame.1
  have final : PackageVersions.captureAt (CommonRemoval.realize physical).target
      (CommonRemoval.updated (append p.input idx))=.ok data := by
    unfold CommonRemoval.updated
    rw [PackageVersions.capture_retained,PackageVersions.capture_append_input]
    exact last
  refine ⟨(PackageVersions.pairMeaning PackageNeed.meaning data.1,
    PackageVersions.pairMeaning PackageDefinition.meaning data.2),?_,?_,?_⟩
  · simp [PackageVersions.observe,p.inputRead,source,Bind.bind,Except.bind,Pure.pure,Except.pure]
  · simp [PackageVersions.observe,read,mid,Bind.bind,Except.bind,Pure.pure,Except.pure]
  · simp [PackageVersions.observe,targetInput,final,Bind.bind,Except.bind,Pure.pure,Except.pure]

def pool (src : Buffer) (text : Text) : Except String (Result src text) := do
  let p ← RelocationNames.prepare src
  let c ← SymbolRunpathChoice.capture src
  let data ← MonadAttach.attach (PackageVersions.captureAt src p.input)
  let r ← choose p c data.val text
  let d ← MonadAttach.attach (StableRemoval.remove r.target)
  have reads := sequenceRead p c data.property r
  have actual := reads.choose_spec
  have eq := Except.ok.inj (actual.1.symm.trans d.property)
  return ⟨r.policy,r.target,d.val.target,r.effect,RehomeRemoval.restoration r.effect d.val.effect,
    actual.2.1,eq ▸ actual.2.2.1,eq ▸ actual.2.2.2.1,eq ▸ actual.2.2.2.2.1,by
      obtain ⟨value,old,_⟩ := actual.2.1.2
      exact eq ▸ RoleGeometry.contents_three actual.2.2.2.2.2 actual.2.1.1 actual.2.2.1.1 ⟨value,old⟩⟩

def rehomeWith (watchPolicy : InsertionContext.WatchPolicy) (src : Buffer) (text : Text) : Except String (Result src text) := do
  let r ← MonadAttach.attach (PackageVersions.runPackageSequenceFor watchPolicy src text EagerPlaced.policy)
  return ⟨"rehome",r.val.middle,r.val.output,r.val.setEffect,r.val.restored,
    r.val.middleRoles,r.val.finalRoles,by
      obtain ⟨a,_,old,mid,last⟩ := PackageVersions.package_sequence_sound r.property
      exact ⟨_,old,mid,last⟩,(EagerPlaced.public_reads r.property).1,by
      obtain ⟨value,old,_⟩ := r.val.middleRoles.2
      exact RoleGeometry.contents_three (EagerPlaced.public_reads r.property).2
        r.val.middleRoles.1 r.val.finalRoles.1 ⟨value,old⟩⟩

/-- Both covers establish the same independently re-elected runtime contents.
The adjacent request itself never falls back to another physical observation. -/
def rehomeFor (requested : InsertionContext.WatchPolicy) (src : Buffer) (text : Text) :
    Except String (Result src text) :=
  match rehomeWith requested src text with
  | .ok result => .ok result
  | .error err => match requested with
    | .adjacent => .error err
    | .jmprel => rehomeWith .adjacent src text

def runFor (watchPolicy : InsertionContext.WatchPolicy) (src : Buffer) (text : Text) : Except String (Result src text) :=
  match pool src text with
  | .ok r => .ok r
  | .error first => match rehomeFor watchPolicy src text with
    | .ok r => .ok r
    | .error last => .error s!"stored/vacant: {first}; rehome: {last}"
abbrev rehome := rehomeFor .adjacent
abbrev run := runFor .adjacent
end ElfDenotation.PackagingAppend
