import Patchelf.CLI.FlagArgs
namespace OriginalComparison.ForceArgs
open Patchelf.CLI

def fields (text dest file : String) (force : Bool := true) : FlagArgs :=
  {flags := if force then ["--force-rpath"] else [], values := [("--output",.inl dest),("--set-rpath",.inr text.toUTF8)], files := #[file]}

private def preFile (text dest : String) (force : Bool) : FlagArgs :=
  {flags := if force then ["--force-rpath"] else [], values := [("--output",.inl dest),("--set-rpath",.inr text.toUTF8)]}

def argv (text dest file : String) (force : Bool := true) : List String :=
  (if force then ["--force-rpath"] else []) ++ ["--set-rpath",text,"--output",dest,file]

theorem arguments (text dest file : String) (raw : text.contains '�' = false)
    (path : text.startsWith "@" = false) (name : dest.startsWith "@" = false)
    (force : Bool)
    (tail : parseFlagArgs.go true [file] (preFile text dest force) (if force then 6 else 5) = pure (.files (fields text dest file force))) :
    parseFlagArgs (argv text dest file force) {} true = pure (.files (fields text dest file force)) := by
  cases force
  · change (do
      let bytes ← resolvePathValue text 2 true
      let value ← resolveValue dest
      parseFlagArgs.go true [file] {values := [("--output",.inl value),("--set-rpath",.inr bytes)]} 5) = _
    simpa [resolvePathValue,operandBytes,resolveValue,path,raw,name,preFile] using tail
  · change (do
      let bytes ← resolvePathValue text 3 true
      let value ← resolveValue dest
      parseFlagArgs.go true [file] {flags := ["--force-rpath"], values := [("--output",.inl value),("--set-rpath",.inr bytes)]} 6) = _
    simpa [resolvePathValue,operandBytes,resolveValue,path,raw,name,preFile] using tail

theorem parsed (text dest file : String) (raw : text.contains '�' = false)
    (path : text.startsWith "@" = false) (name : dest.startsWith "@" = false)
    (help : file ≠ "--help") (short : file ≠ "-h") (version : file ≠ "--version")
    (replace : file ≠ "--replace-needed") (sw : file ∉ switches)
    (op : file ∉ operands) (force : Bool := true) :
    parseFlagArgs (argv text dest file force) {} true = pure (.files (fields text dest file force)) := by
  apply arguments text dest file raw path name force
  rw [parseFlagArgs.go]
  · simp [sw,op,parseFlagArgs.go,preFile,fields,FlagArgs.value,FlagArgs.pathValue,FlagArgs.has,List.lookup]
    rfl
  all_goals first | assumption | simp
end OriginalComparison.ForceArgs
