import NormalPoolEager
import NormalPoolVersions
import EagerRehomeSequence
namespace ElfDenotation.PackagingRunpath
open Growth LocalRoles RoleCore RelocationNames
local instance : QueryPolicy := aarch64Names

def SameThree (observe : Buffer → Except String α) (src middle output : Buffer) : Prop :=
  ∃ value, observe src=.ok value ∧ observe middle=.ok value ∧ observe output=.ok value

/-- Requested path/ordered declared names, full optional RELA roles and ABI-name
queries, eager version indices and elected GNU requirements are read from each
file. This is a bounded observer contract, not complete loader equivalence. -/
structure Result (src : Buffer) (text : Text) where
  sequence : NormalRunpath.Result src text
  versions : SameThree PackageVersions.observe src sequence.middle sequence.output
  indices : SameThree EagerVersym.observe src sequence.middle sequence.output

def pool (src : Buffer) (text : Text) : Except String (Result src text) := do
  let result ← MonadAttach.attach (NormalRunpath.pool src text PackageVersionRunpath.permits)
  return ⟨result.val,PackageVersions.pool_versions result.property,
    NormalRunpath.pool_eager (by intro p writes checked; exact (Bool.and_eq_true_iff.mp checked).1) result.property⟩

def rehome (src : Buffer) (text : Text) : Except String (Result src text) := do
  let result ← MonadAttach.attach (PackageVersions.runPackageSequence src text EagerPlaced.policy)
  return ⟨NormalRunpath.fromRehome result.val,by
    obtain ⟨a,_,old,middle,final⟩ := PackageVersions.package_sequence_sound result.property
    exact ⟨_,old,middle,final⟩,EagerPlaced.public_eager result.property⟩

/-- All enrolled observations guard candidates before placement. Every fallback
uses the original input. Both files are published only after standalone removal. -/
def run (src : Buffer) (text : Text) : Except String (Result src text) :=
  match pool src text with
  | .ok result => .ok result
  | .error first =>
    match rehome src text with
    | .ok result => .ok result
    | .error last => .error ("stored/fresh: " ++ first ++ "; rehome: " ++ last)

/-- Independent original-source reader/resource alternatives; no future target
reader, validator, writer WP, or target qualification is an applicability field. -/
def Useful (src : Buffer) (text : Text) : Prop :=
  Nonempty (PackageVersionRunpath.Ready src text) ∨
    Nonempty (PackageVersions.PkgRehomeReady src text EagerPlaced.policy)

theorem pool_useful (ready : PackageVersionRunpath.Ready src text) :
    ∃ result, pool src text = .ok result := by
  obtain ⟨result,ran⟩ := NormalRunpath.pool_useful ready
  simp only [pool,SharedLoadGeometry.attach_ok _ ran,Bind.bind,Except.bind,Pure.pure,Except.pure]
  exact ⟨_,rfl⟩

theorem rehome_useful (ready : PackageVersions.PkgRehomeReady src text EagerPlaced.policy) :
    ∃ result, rehome src text = .ok result := by
  obtain ⟨result,ran,_⟩ := PackageVersions.package_sequence_useful ready
  simp only [rehome,SharedLoadGeometry.attach_ok _ ran,Bind.bind,Except.bind,Pure.pure,Except.pure]
  exact ⟨_,rfl⟩

theorem useful (source : Useful src text) : ∃ result, run src text = .ok result := by
  cases first : pool src text with
  | ok result => exact ⟨result,by simp only [run,first]⟩
  | error err =>
    rcases source with ready | ready
    · obtain ⟨ready⟩ := ready
      obtain ⟨result,yes⟩ := pool_useful ready
      simp [first] at yes
    · obtain ⟨ready⟩ := ready
      obtain ⟨result,yes⟩ := rehome_useful ready
      exact ⟨result,by simp only [run,first,yes]⟩
end ElfDenotation.PackagingRunpath
