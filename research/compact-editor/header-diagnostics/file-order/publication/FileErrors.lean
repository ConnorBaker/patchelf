import AbiFile
open Editor CommandLaw
open private OSAbi.parsed from AbiFile
open private writeFile from Editor.Output
namespace FileErrors

/-- A failed original file read ends the actual byte-argv call before any edit. -/
theorem readFailed (keep : Bool) (file name operation : String) (plain : file.startsWith "-" = false)
    (literal : name.startsWith "@" = false)
    (quiet : (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env)
    (failed : SearchPath.bounded file.toByteArray env = .error (operation,reason) next) :
    mainBytes ((OSAbi.args keep name file).map String.toUTF8) w =
      (do (← IO.getStderr).putStrLn s!"patchelf: {operation} '{file}': {SearchPath.reason reason}"
          return 1 : IO UInt32) next := by
  rw [mainBytes_text, singleCommand _ (by cases keep <;> rfl) file false false none {} keep (some name) none
    (OSAbi.parsed keep file name plain literal)]
  have opening : readFileMode file w = .error (IO.userError s!"{operation} '{file}': {SearchPath.reason reason}") next := by
    simp [-bind_pure_comp,readFileMode,bindIO,quiet,SearchPath.readFile,EIO.adapt,failed]
  simp [-bind_pure_comp,fileErrors,fileAction,catchIO,bindIO,opening] <;> fileResult

/-- On a changed header, even a late write error uses the actual syscall's text in its world. -/
theorem writeFailed (keep : Bool) (file name detail : String) (plain : file.startsWith "-" = false)
    (literal : name.startsWith "@" = false) (parsedName : Header.parseName name = .ok abi)
    (head : Header.check src = .ok ()) (different : Header.osAbi src ≠ some abi)
    (quiet : (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env)
    (read : SearchPath.readFile file env = .ok src wr)
    (failed : writeFile (file.toByteArray.push 0) (Header.setOsAbi src abi) wr = .error (errno,detail) next) :
    mainBytes ((OSAbi.args keep name file).map String.toUTF8) w =
      (do (← IO.getStderr).putStrLn s!"patchelf: {detail}"
          return 1 : IO UInt32) next := by
  rw [mainBytes_text,(OSAbi.changed keep file name plain literal parsedName head different quiet read).2.2.2]
  have text : toString (IO.userError detail) = detail := rfl
  have stringText (s : String) : toString s = s := rfl
  cases stream : IO.getStderr next with
  | mk dest state =>
    cases line : dest.putStrLn ("patchelf: " ++ detail) state <;>
      simp [-bind_pure_comp,writeBytes,catchIO,bindIO,EIO.adapt,failed,baseLift,stream,text,stringText,line] <;> rfl
end FileErrors
#print axioms FileErrors.readFailed
#print axioms FileErrors.writeFailed
