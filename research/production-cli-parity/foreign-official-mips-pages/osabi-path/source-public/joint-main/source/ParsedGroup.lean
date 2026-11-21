import GroupDispatch
import LiteralArgs
import OperandLaw

open Patchelf.CLI ModeCommand.Literal
namespace GroupDispatch

def argv (text abi dest file : String) (force : Bool) : List String :=
  (if force then ["--force-rpath"] else []) ++
    ["--output",dest,"--set-os-abi",abi,"--set-rpath",text,file]

private theorem ioPure (x : α) (f : α → IO β) : ((pure x : IO α) >>= f) = f x := rfl

theorem parsed (n : Names text dest file) (plain : abi.startsWith "@" = false)
    (clean : abi.contains '�' = false) (force : Bool) :
    parseFlagArgs (argv text abi dest file force) {} true =
      pure (.files (arguments text.toUTF8 abi dest force #[file])) := by
  have tail (i : Nat) :
      parseFlagArgs.go true [file] (arguments text.toUTF8 abi dest force #[]) i =
        pure (.files (arguments text.toUTF8 abi dest force #[file])) := by
    rw [parseFlagArgs.go]
    · simp [n.switch,n.operand,parseFlagArgs.go,arguments,FlagArgs.value,FlagArgs.pathValue,
        FlagArgs.has,List.lookup]
      rfl
    all_goals first | exact n.help | exact n.short | exact n.version | exact n.replacement | simp
  cases force
  · change (do let d ← resolveValue dest
               parseFlagArgs.go true ["--set-os-abi",abi,"--set-rpath",text,file]
                 {flags := [], values := [("--output",.inl d)]} 3) = _
    simp only [resolveValue,n.output,Bool.false_eq_true,if_false,ioPure]
    rw [abiLiteral abi 3 _ _ plain clean]
    change (do let b ← resolvePathValue text 6 true
               parseFlagArgs.go true [file] (arguments b abi dest false #[]) 7) = _
    simpa [resolvePathValue,operandBytes,n.counted,n.path] using tail 7
  · change (do let d ← resolveValue dest
               parseFlagArgs.go true ["--set-os-abi",abi,"--set-rpath",text,file]
                 {flags := ["--force-rpath"], values := [("--output",.inl d)]} 4) = _
    simp only [resolveValue,n.output,Bool.false_eq_true,if_false,ioPure]
    rw [abiLiteral abi 4 _ _ plain clean]
    change (do let b ← resolvePathValue text 7 true
               parseFlagArgs.go true [file] (arguments b abi dest true #[]) 8) = _
    simpa [resolvePathValue,operandBytes,n.counted,n.path] using tail 8

end GroupDispatch
#print axioms GroupDispatch.parsed
