import AbiFile
open Editor CommandLaw
open private OSAbi.parsed from AbiFile
open private writeFile from Editor.Output
namespace SystemFileErrors
private theorem baseBind (x : BaseIO α) (f : α → BaseIO β) (w) :
    (x >>= f) w = f (x w).val (x w).state := rfl
private theorem basePure (v : α) (w) : (pure v : BaseIO α) w = ⟨v,w⟩ := rfl

/-- A failed original file read ends the actual byte-argv call before any edit. -/
theorem readFailed (keep : Bool) (file name operation : String) (plain : file.startsWith "-" = false)
    (literal : name.startsWith "@" = false)
    (quiet : (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env)
    (failed : SearchPath.bounded file.toByteArray env = .error (operation,reason) stopped)
    (why : SearchPath.systemReason reason stopped = ⟨detail,next⟩) :
    mainBytes ((OSAbi.args keep name file).map String.toUTF8) w =
      (do (← IO.getStderr).putStrLn s!"patchelf: {operation} '{file}': {detail}"
          return 1 : IO UInt32) next := by
  rw [mainBytes_text, singleCommand _ (by cases keep <;> rfl) file false false none {} keep (some name) none
    (OSAbi.parsed keep file name plain literal)]
  have opening : readFileMode file w = .error (IO.userError s!"{operation} '{file}': {detail}") next := by
    simp [-bind_pure_comp,readFileMode,bindIO,quiet,SearchPath.readFile,adaptFileError,failed,baseBind,basePure,why]
  simp [-bind_pure_comp,fileErrors,fileAction,catchIO,bindIO,opening] <;> fileResult

/-- On a changed header, even a late write error uses the actual syscall's text in its world. -/
theorem writeFailed (keep : Bool) (file name detail : String) (plain : file.startsWith "-" = false)
    (literal : name.startsWith "@" = false) (parsedName : Header.parseName name = .ok abi)
    (head : Header.check src = .ok ()) (different : Header.osAbi src ≠ some abi)
    (quiet : (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env)
    (read : SearchPath.readFile file env = .ok src wr)
    (failed : writeFile (file.toByteArray.push 0) (Header.setOsAbi src abi) wr = .error (errno,op) stopped)
    (why : errnoReason errno stopped = ⟨detail,next⟩) :
    mainBytes ((OSAbi.args keep name file).map String.toUTF8) w =
      (do (← IO.getStderr).putStrLn s!"patchelf: {op ++ detail}"
          return 1 : IO UInt32) next := by
  rw [mainBytes_text,(OSAbi.changed keep file name plain literal parsedName head different quiet read).2.2.2]
  have text : toString (IO.userError (op ++ detail)) = op ++ detail := rfl
  have stringText (s : String) : toString s = s := rfl
  cases stream : IO.getStderr next with
  | mk dest state =>
    cases line : dest.putStrLn ("patchelf: " ++ (op ++ detail)) state <;>
      simp [-bind_pure_comp,writeBytes,catchIO,bindIO,adaptFileError,failed,baseBind,basePure,why,baseLift,stream,text,stringText,line] <;> rfl
end SystemFileErrors
#print axioms SystemFileErrors.readFailed
#print axioms SystemFileErrors.writeFailed
