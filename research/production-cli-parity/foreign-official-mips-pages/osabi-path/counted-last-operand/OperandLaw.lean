import Patchelf.CLI.Flags
open Patchelf.CLI
private theorem ioPure (x : α) (f : α → IO β) : ((pure x : IO α) >>= f) = f x := rfl

/-- File-free text inputs retain the literal string in the original FlagArgs representation. -/
theorem abiLiteral (name : String) (i : Nat) (a : FlagArgs) (rest : List String)
    (plain : name.startsWith "@" = false) (clean : name.contains '�' = false) :
    parseFlagArgs.go true ("--set-os-abi" :: name :: rest) a i =
    parseFlagArgs.go true rest { a with values := ("--set-os-abi", .inl name) :: a.values } (i+2) := by
  rw [parseFlagArgs.go]
  · simp [switches,operands,resolvePathValue,operandBytes,plain,clean,ioPure,String.fromUTF8?,name.isValidUTF8,String.fromUTF8]
  all_goals simp

/-- Each occurrence performs its counted read before parsing any later argument. -/
theorem abiOperand (name : String) (process : Bool) (i : Nat) (a : FlagArgs) (rest : List String) :
    parseFlagArgs.go process ("--set-os-abi" :: name :: rest) a i = (do
      let bytes ← resolvePathValue name (i+1) process
      parseFlagArgs.go process rest
        {a with values := ("--set-os-abi", .inl ((String.fromUTF8? bytes).getD "")) :: a.values} (i+2)) := by
  rw [parseFlagArgs.go]
  · simp [switches,operands,ioPure]
  all_goals simp
