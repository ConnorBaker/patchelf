import OneInput
open Editor CommandLaw
open private Word Word.text Word.bytes options change afterInterpreterPrint from Main
namespace Resident
def args (file old new : String) := ["--replace-needed",old,new,file]
theorem parsed (file old new : String) (plain : file.startsWith "-" = false) :
    textOptions start (args file old new) =
      pure (some (fileCommand (some file) false none false {} false false none none [(old.toByteArray,new.toByteArray)])) := by
  simp only [args,textOptions,List.map_cons,List.map_nil]
  unfold start fileCommand
  rw [options,options]
  · simp [options,Option.toArray,Word.bytes]
  all_goals intros; cases (by assumption : Word.text file = _); revert plain; decide +kernel

theorem file {src out : ByteArray} (file old new : String) (plain : file.startsWith "-" = false)
    (header : Header.check src = .ok ()) (cache : Dynamic.cacheMarker src = false) (changed : out ≠ src)
    (edited : Dynamic.edit src (Dynamic.replaceNeeded [(old.toByteArray,new.toByteArray)]) = .ok out)
    (quiet : (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env) (read : IO.FS.readBinFile file env = .ok src wr) :
    mainBytes ((args file old new).map String.toUTF8) w = (do
      try writeOutput file out; return 0
      catch e => (← IO.getStderr).putStrLn s!"patchelf: {e}"; return 1 : IO UInt32) wr := by
  have act : change src (fileCommand (some file) false none false {} false false none none [(old.toByteArray,new.toByteArray)]) = pure out := by
    simp [change,afterInterpreterPrint,fileCommand,header,cache,edited,ResolutionCache.edit,IO.ofExcept,
      show ByteArray.empty.isEmpty = true from rfl]
  rw [mainBytes_text,singleCommand _ rfl file false false none {} false none none (parsed file old new plain)]
  simp [fileErrors,fileAction,catchIO,bindIO,readFileMode_quiet quiet read,act,pureIO,changed,bne]
  simp only [← bind_pure_comp,bindIO]
  cases writeOutput file out wr <;> fileResult
end Resident
