import AppendedRoleGeometry
import RehomeSequence
namespace ElfDenotation.NormalRunpath
open Growth LocalRoles RoleCore RelocationNames
local instance : QueryPolicy := aarch64Names

inductive Placement | pool | rehome deriving Repr, DecidableEq

/-- Each observation is re-elected from its own file. This base contract does not
assert GNU version-string, VERSYM, symbol-binding or loader equivalence. -/
structure Result (src : Buffer) (text : Text) where
  middle : Buffer
  output : Buffer
  placement : Placement
  produced : (∃ extra r, setWith src text extra = .ok r ∧ middle = r.target) ∨
    (∃ r, TypedGapInsertion.realize src (some (.runpath,text)) = .ok r ∧ middle = r.val)
  removed : (∃ r, StableRemoval.remove middle = .ok r ∧ output = r.target) ∨
    (∃ r, RolePlacementOperations.remove middle = .ok r ∧ output = r.val.target)
  setEffect : SymbolRunpathChoice.Effect src middle text
  restored : SymbolRunpathChoice.observe output = SymbolRunpathChoice.observe src
  middleRoles : RolePlacementOperations.Preserved src middle
  finalRoles : RolePlacementOperations.Preserved src output

def finishPool (r : SymbolRunpathChoice.Result src text)
    (setRun : setWith src text extra = .ok r) (d : StableRemoval.Result r.target)
    (removed : StableRemoval.remove r.target = .ok d) : Result src text := by
  refine ⟨r.target,d.target,.pool,Or.inl ⟨extra,r,setRun,rfl⟩,Or.inl ⟨d,removed,rfl⟩,r.effect,
    RehomeRemoval.restoration r.effect d.effect,?_,?_⟩
  · obtain ⟨actual,run,_,value,old,_⟩ := setWith_removal setRun
    cases Except.ok.inj (run.symm.trans removed)
    exact ⟨setWith_geometry setRun,value,(setWith_retains setRun).symm.trans old,old⟩
  · obtain ⟨actual,run,geo,value,old,next⟩ := setWith_removal setRun
    cases Except.ok.inj (run.symm.trans removed)
    exact ⟨geo.trans (setWith_geometry setRun),value,(setWith_retains setRun).symm.trans old,next⟩

def pool (src : Buffer) (text : Text) (extra : Plan src → List (Nat × Nat) → Bool) : Except String (Result src text) := do
  let r ← MonadAttach.attach (setWith src text extra)
  let d ← MonadAttach.attach (StableRemoval.remove r.val.target)
  return finishPool r.val r.property d.val d.property

def fromRehome (r : RelocationNames.Sequence src text) : Result src text :=
  ⟨r.middle,r.output,.rehome,Or.inr r.produced,Or.inr r.removed,r.setEffect,r.restored,r.middleRoles,r.finalRoles⟩

/-- Both in-place candidates inspect their source guard before selection. The
rehome fallback starts again from the original bytes, never a rejected output. -/
def run (src : Buffer) (text : Text) (extra : Plan src → List (Nat × Nat) → Bool) : Except String (Result src text) :=
  match pool src text extra with
  | .ok r => .ok r
  | .error _ => fromRehome <$> RelocationNames.runSequence src text

/-- This is a union of independently source-executable admissions. The fallback
classifier computes original-file geometry and reader checks, not target checks. -/
def Useful (src : Buffer) (text : Text) (extra : Plan src → List (Nat × Nat) → Bool) : Prop :=
  Nonempty (Ready src text extra) ∨ ∃ evidence, qualifySequence src text = .ok evidence

theorem pool_useful (ready : Ready src text extra) : ∃ r, pool src text extra = .ok r := by
  obtain ⟨r,setRun⟩ := setWith_success ready
  obtain ⟨d,removed,_⟩ := setWith_removal setRun
  simp only [pool,SharedLoadGeometry.attach_ok _ setRun,SharedLoadGeometry.attach_ok _ removed,
    Bind.bind,Except.bind,Pure.pure,Except.pure]
  exact ⟨_,rfl⟩

theorem useful (source : Useful src text extra) : ∃ r, run src text extra = .ok r := by
  cases first : pool src text extra with
  | ok r => exact ⟨r,by simp only [run,first]⟩
  | error msg =>
    rcases source with ready | ⟨e,accepted⟩
    · obtain ⟨ready⟩ := ready
      obtain ⟨r,yes⟩ := pool_useful ready
      simp [first] at yes
    · obtain ⟨r,yes⟩ := sequence_admitted accepted
      exact ⟨fromRehome r,by simp only [run,first,yes,Functor.map,Except.map]⟩
end ElfDenotation.NormalRunpath
