import EagerRehomeSequence
namespace ElfDenotation.EagerPlaced
open Growth LocalRoles RoleCore RelocationNames PackageVersions
theorem useful (a : PkgRehomeReady src text policy) :
    ∃ r, runPackageSequence src text policy = .ok r ∧ runSequence src text = .ok r ∧
      (PackageVersions.observe src = .ok (dataMeaning a.data) ∧
       PackageVersions.observe r.middle = .ok (dataMeaning a.data) ∧
       PackageVersions.observe r.output = .ok (dataMeaning a.data)) ∧
      (∃ v, EagerVersym.observe src = .ok v ∧ EagerVersym.observe r.middle = .ok v ∧
       EagerVersym.observe r.output = .ok v) := by
  obtain ⟨r,actual,old,versions⟩ := package_sequence_useful a
  exact ⟨r,actual,old,versions,sequence_eager a.placement a.permitted r⟩
end ElfDenotation.EagerPlaced
