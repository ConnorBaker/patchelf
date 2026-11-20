import PackageVersionRead
namespace ElfDenotation.PackageVersionRunpath
set_option linter.concreteInstances false
open Growth LocalRoles RoleCore TypedRelocations RuntimeRoles RuntimeSymbolBindings
open EagerVersym (SameRead)
variable [RelocationNames.QueryPolicy]

def permits (p : RelocationNames.Plan src) (writes : List PackageVersions.Range) :=
  EagerVersym.permits p.roles writes &&
    match PackageVersions.captureAt src p.input with
    | .error _ => false
    | .ok data => PackageVersions.safe p.input data writes

def set (src : Buffer) (text : Text) := RelocationNames.setWith src text permits

abbrev Ready (src : Buffer) (text : Text) := RelocationNames.Ready src text permits
def Effect (src dst : Buffer) (text : Text) : Prop :=
  EagerVersym.Effect src dst text ∧ SameRead PackageVersions.observe src dst

theorem retained (p : RelocationNames.Plan src) (idx : Fin (256^8))
    (targetInput : readInput dst = .ok (append p.input idx))
    (base : RelocationNames.clear p writes = true) (checked : permits p writes = true)
    (fr : SymbolRunpathChoice.Framed src dst writes) :
    (SameRead RelocationNames.roleRows src dst ∧ SameRead EagerVersym.observe src dst) ∧
        SameRead PackageVersions.observe src dst := by
  obtain ⟨eager,versions⟩ := Bool.and_eq_true_iff.mp checked
  refine ⟨EagerVersym.retained p idx targetInput base eager fr,?_⟩
  cases old : PackageVersions.captureAt src p.input with
  | error e => simp [old] at versions
  | ok data =>
    simp only [old] at versions
    have out := PackageVersions.capture_frame old versions fr idx
    exact ⟨(PackageVersions.pairMeaning PackageNeed.meaning data.1,PackageVersions.pairMeaning PackageDefinition.meaning data.2),by simp [PackageVersions.observe,p.inputRead,old,Bind.bind,Except.bind,Pure.pure,Except.pure],
      by simp [PackageVersions.observe,targetInput,out,Bind.bind,Except.bind,Pure.pure,Except.pure]⟩

theorem sound (ran : set src text = .ok result) : Effect src result.target text := by
  obtain ⟨base,rows,versions⟩ := RelocationNames.setWith_observation (fun p idx _ {_} read clear checked fr =>
    retained p idx read clear checked fr) ran
  exact ⟨⟨base,rows⟩,versions⟩

theorem useful (ready : Ready src text) :
    ∃ result, set src text = .ok result ∧ Effect src result.target text := by
  obtain ⟨r,ran⟩ := RelocationNames.setWith_success ready
  exact ⟨r,ran,sound ran⟩
end ElfDenotation.PackageVersionRunpath
