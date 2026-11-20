import Patchelf.CLI.FlagArgs
namespace OriginalComparison.ForceArgs
open Patchelf.CLI

def fields (text dest file : String) : FlagArgs :=
  {flags := ["--force-rpath"], values := [("--output",.inl dest),("--set-rpath",.inr text.toUTF8)], files := #[file]}

private def preFile (text dest : String) : FlagArgs :=
  {flags := ["--force-rpath"], values := [("--output",.inl dest),("--set-rpath",.inr text.toUTF8)]}

theorem arguments (text dest file : String) (raw : text.contains '�' = false)
    (path : text.startsWith "@" = false) (name : dest.startsWith "@" = false)
    (tail : parseFlagArgs.go true [file] (preFile text dest) 6 = pure (.files (fields text dest file))) :
    parseFlagArgs ["--force-rpath","--set-rpath",text,"--output",dest,file] {} true = pure (.files (fields text dest file)) := by
  change (do
    let bytes ← resolvePathValue text 3 true
    let value ← resolveValue dest
    parseFlagArgs.go true [file] {flags := ["--force-rpath"], values := [("--output",.inl value),("--set-rpath",.inr bytes)]} 6) = _
  simpa [resolvePathValue,operandBytes,resolveValue,path,raw,name,preFile] using tail

theorem parsed (text dest file : String) (raw : text.contains '�' = false)
    (path : text.startsWith "@" = false) (name : dest.startsWith "@" = false)
    (help : file ≠ "--help") (short : file ≠ "-h") (version : file ≠ "--version")
    (replace : file ≠ "--replace-needed") (sw : file ∉ switches)
    (op : file ∉ operands) :
    parseFlagArgs ["--force-rpath","--set-rpath",text,"--output",dest,file] {} true =
      pure (.files (fields text dest file)) := by
  apply arguments text dest file raw path name
  rw [parseFlagArgs.go]
  · simp [sw,op,parseFlagArgs.go,preFile,fields,FlagArgs.value,FlagArgs.pathValue,FlagArgs.has,List.lookup]
    rfl
  all_goals first | assumption | simp
end OriginalComparison.ForceArgs
