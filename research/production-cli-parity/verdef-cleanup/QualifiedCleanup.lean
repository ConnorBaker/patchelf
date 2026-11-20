import QualifySelection
import UsefulCleanup
namespace Patchelf.Research.VerdefPath
open Elf ClassView

/-- The entire actual-writer conclusion is retained, rather than just its success bit. -/
abbrev CleanupEffect (a : Input) (src text : ByteArray) (force : Bool) (page : Nat) : Prop :=
  let expected := a.refs.map (editedRef (a.oldTag src) text)
  let lo := (a.window src).pos
  ∃ dst, setClassPath src text force none page false = .ok dst ∧ view dst = .ok a.v ∧
    a.v.dynamicStrings dst = .ok expected ∧ runtimeStrings a.v dst = .ok expected ∧
    a.v.versionDefinitions dst = .ok a.defs ∧ dst.extract lo (lo+a.old.size) ≠ a.old ∧
    ∀ k, text.size < k → k < a.old.size → dst[lo+k]? = some 88

/-- One source Input crosses all source qualifications and the actual useful-success theorem.
    No future parse, output validation, writer execution or target checker is a source gate. -/
def certifiedCleanup? (src text : ByteArray) (force : Bool) (page : Nat) :
    Except String (Σ a : Input, PLift (CleanupEffect a src text force page)) := do
  let ⟨a,⟨g,r,present⟩⟩ ← sourcePacket? src text force
  let ⟨e,⟨q⟩⟩ ← sourceSelection? a src
  return ⟨a,⟨useful_cleanup a src text force page e g r q present⟩⟩
end Patchelf.Research.VerdefPath
