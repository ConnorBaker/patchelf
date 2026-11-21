import ParsedGroup
open Patchelf.CLI ModeCommand.Literal
namespace GroupDispatch
def secondArgs (text : ByteArray) (abi dest : String) (force : Bool) (files : Array String) : FlagArgs :=
  {flags := if force then ["--force-rpath"] else [], files,
   values := [("--set-os-abi", .inl abi), ("--set-rpath", .inr text), ("--output", .inl dest)]}

def secondArgv (text abi dest file : String) (force : Bool) : List String :=
  (if force then ["--force-rpath"] else []) ++
    ["--output",dest,"--set-rpath",text,"--set-os-abi",abi,file]

private theorem ioPure (x : α) (f : α → IO β) : ((pure x : IO α) >>= f) = f x := rfl

theorem parsedSecond (n : Names text dest file) (plain : abi.startsWith "@" = false)
    (clean : abi.contains '�' = false) (force : Bool) :
    parseFlagArgs (secondArgv text abi dest file force) {} true =
      pure (.files (secondArgs text.toUTF8 abi dest force #[file])) := by
  have tail (i : Nat) :
      parseFlagArgs.go true [file] (secondArgs text.toUTF8 abi dest force #[]) i =
        pure (.files (secondArgs text.toUTF8 abi dest force #[file])) := by
    rw [parseFlagArgs.go]
    · simp [n.switch,n.operand,parseFlagArgs.go,secondArgs,FlagArgs.value,FlagArgs.pathValue,
        FlagArgs.has,List.lookup]
      rfl
    all_goals first | exact n.help | exact n.short | exact n.version | exact n.replacement | simp
  cases force
  · change (do let d ← resolveValue dest
               parseFlagArgs.go true ["--set-rpath",text,"--set-os-abi",abi,file]
                 {flags := [], values := [("--output",.inl d)]} 3) = _
    simp only [resolveValue,n.output,Bool.false_eq_true,if_false,ioPure]
    change (do let b ← resolvePathValue text 4 true
               parseFlagArgs.go true ["--set-os-abi",abi,file]
                 {flags := [], values := [("--set-rpath",.inr b),("--output",.inl dest)]} 5) = _
    simp [resolvePathValue,operandBytes,n.counted,n.path,ioPure]
    rw [abiLiteral abi 5 _ _ plain clean]
    exact tail 7
  · change (do let d ← resolveValue dest
               parseFlagArgs.go true ["--set-rpath",text,"--set-os-abi",abi,file]
                 {flags := ["--force-rpath"], values := [("--output",.inl d)]} 4) = _
    simp only [resolveValue,n.output,Bool.false_eq_true,if_false,ioPure]
    change (do let b ← resolvePathValue text 5 true
               parseFlagArgs.go true ["--set-os-abi",abi,file]
                 {flags := ["--force-rpath"], values := [("--set-rpath",.inr b),("--output",.inl dest)]} 6) = _
    simp [resolvePathValue,operandBytes,n.counted,n.path,ioPure]
    rw [abiLiteral abi 6 _ _ plain clean]
    exact tail 8
end GroupDispatch
