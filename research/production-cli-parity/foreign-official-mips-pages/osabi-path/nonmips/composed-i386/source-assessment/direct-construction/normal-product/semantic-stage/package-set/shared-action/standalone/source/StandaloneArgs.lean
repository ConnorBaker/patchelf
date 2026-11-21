import GroupDispatch
import ArgSyntax
import OperandLaw
open Patchelf.CLI ClassLiteral GroupDispatch
namespace OrdinaryI386

def argv (text dest file : String) (force : Bool) : List String :=
  (if force then ["--force-rpath"] else []) ++ ["--output",dest,"--set-rpath",text,file]

theorem parsed (n : Names text dest file) (force : Bool) :
    parseFlagArgs (argv text dest file force) {} true =
      pure (.files (pathArgs text.toUTF8 dest force #[file])) := by
  have tail (i : Nat) : parseFlagArgs.go true [file] (pathArgs text.toUTF8 dest force #[]) i =
        pure (.files (pathArgs text.toUTF8 dest force #[file])) := by
    rw [parseFlagArgs.go]
    · simp [n.switch,n.operand,parseFlagArgs.go,pathArgs,FlagArgs.value,FlagArgs.pathValue,
        FlagArgs.has,List.lookup]
      rfl
    all_goals first | exact n.help | exact n.short | exact n.version | exact n.replacement | simp
  cases force
  · change (do let d ← resolveValue dest
               let b ← resolvePathValue text 4 true
               parseFlagArgs.go true [file] (pathArgs b d false #[]) 5) = _
    simpa [resolveValue,n.output,resolvePathValue,operandBytes,n.counted,n.path] using tail 5
  · change (do let d ← resolveValue dest
               let b ← resolvePathValue text 5 true
               parseFlagArgs.go true [file] (pathArgs b d true #[]) 6) = _
    simpa [resolveValue,n.output,resolvePathValue,operandBytes,n.counted,n.path] using tail 6
end OrdinaryI386
