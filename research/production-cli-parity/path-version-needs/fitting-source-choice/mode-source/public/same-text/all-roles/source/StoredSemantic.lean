import StoredSource
import ModeChecked
import CountedProof
import Patchelf.CLI.PathOccurrences
open Patchelf.Elf ClassView StoredNeeded MappedPathSet
open Patchelf.Research Soname Patchelf.CLI
namespace MixedStored
set_option maxRecDepth 4096
attribute [local irreducible] pathNameSource check VersionSupport.ModeChecked.checkedFromPlan enroll

abbrev Semantic (src text : ByteArray) (force : Bool) (s : PathNameSource) (ws : Words) : Prop :=
 check src s text force (emit src ws) = .ok (emit src ws) ∧
 (Option.map normalize <$> pathNameRoles (emit src ws)) = .ok (some (setMeaning s.meaning text force)) ∧
 VersionSupport.VersionReads src (emit src ws) s ∧
 finish src s text force (emit src ws)
  (some (PathOccurrences.repairVersion src s text force)) = .ok (emit src ws)

/-- Source-byte resources for already enrolled actual stored assignments.
The range identifies an original spelling; no spelling write is required. -/
def semanticAt (src text : ByteArray) (force : Bool) (s : PathNameSource) (ws : Words)
 (input : pathNameSource src = .ok (some s)) (area : Span) (start len : Nat) :
 Except String (PLift (Semantic src text force s ws)) := do
 let ⟨t,seen,checked,_,versions⟩ ← VersionSupport.ModeChecked.checkedFromPlan src text force ws area start len
 let ⟨inactive⟩ ← demand (bounded s = false ∨ supported s = false) "active cleanup profile"
 have same : t = s := Option.some.inj (Except.ok.inj (seen.symm.trans input))
 return ⟨by simpa only [same] using checked,
  by simpa only [same] using (checked_meaning checked).2,
  by simpa only [same] using versions,by
   subst t
   have clean : cleanup src s (emit src ws) = .ok (emit src ws) := by
    obtain ⟨target,demands,bindings,opened,rest⟩ := versions
    unfold cleanup
    rw [opened]
    rcases inactive with h | h <;> simp only [h,Bool.and_false,Bool.false_and,Bool.not_false,↓reduceIte]
    all_goals rfl
   simp only [finish,clean,Except.toOption,Option.getD,checked]; rfl⟩


def semantic (src text : ByteArray) (force : Bool) (area : Span) (start len : Nat) :
 Except String {record : PathNameSource × Words //
  pathNameSource src = .ok (some record.1) ∧
  stored src record.1 (if force then 15 else 29) text = .ok (emit src record.2) ∧
  Semantic src text force record.1 record.2} := do
 let ⟨(s,ws),input,computed,_,_,_⟩ ← enroll src text force
 let ⟨resource⟩ ← semanticAt src text force s ws input area start len
 return ⟨(s,ws),input,computed,resource⟩
end MixedStored
#print axioms MixedStored.semanticAt
#print axioms MixedStored.semantic
