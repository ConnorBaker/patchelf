import ModeFile
open Patchelf.CLI
namespace ModeCommand.Literal

def argv (text dest file : String) (force : Bool) : List String :=
  (if force then ["--force-rpath"] else []) ++ ["--output",dest,"--set-rpath",text,file]

/-- The last argument is an input filename in the actual flag grammar. -/
structure Names (text dest file : String) : Prop where
  counted : text.contains '�' = false
  path : text.startsWith "@" = false
  output : dest.startsWith "@" = false
  destName : dest ≠ ""
  fileName : file ≠ ""
  help : file ≠ "--help"
  short : file ≠ "-h"
  version : file ≠ "--version"
  replacement : file ≠ "--replace-needed"
  switch : file ∉ switches
  operand : file ∉ operands

def args (text : ByteArray) (dest file : String) (force : Bool) : FlagArgs :=
  {request text dest force with files:=#[file]}

theorem parsed (n : Names text dest file) (force : Bool) :
    parseFlagArgs (argv text dest file force) {} true =
      pure (.files (args text.toUTF8 dest file force)) := by
  have tail :
      parseFlagArgs.go true [file] (request text.toUTF8 dest force) (if force then 6 else 5) =
      pure (.files (args text.toUTF8 dest file force)) := by
    rw [parseFlagArgs.go]
    · simp [n.switch,n.operand,parseFlagArgs.go,request,args,
        FlagArgs.value,FlagArgs.pathValue,FlagArgs.has,List.lookup]
      rfl
    all_goals first | exact n.help | exact n.short | exact n.version | exact n.replacement | simp
  cases force
  · change (do let v ← resolveValue dest
               let bytes ← resolvePathValue text 4 true
               parseFlagArgs.go true [file] {values := [("--set-rpath",.inr bytes),("--output",.inl v)]} 5) = _
    simpa [resolvePathValue,operandBytes,resolveValue,n.counted,n.path,n.output,request] using tail
  · change (do let v ← resolveValue dest
               let bytes ← resolvePathValue text 5 true
               parseFlagArgs.go true [file] {flags:=["--force-rpath"],values := [("--set-rpath",.inr bytes),("--output",.inl v)]} 6) = _
    simpa [resolvePathValue,operandBytes,resolveValue,n.counted,n.path,n.output,request] using tail

theorem missingOutput : parseFlagArgs ["--output"] {} true = throw (IO.userError "missing argument") := rfl
end ModeCommand.Literal
