import OneInput
import FirstPath
import FileReading
open Editor Header Dynamic CommandLaw FileReading
open private lookupAbsent from FirstPath
open private Command Word Word.text Word.bytes options fileEdit withHeader argument afterInterpreterPrint from Main

namespace OnceEntry
def args (reverse : Bool) (file path : String) :=
  (if reverse then ["--no-default-lib","--set-rpath",path] else ["--set-rpath",path,"--no-default-lib"]) ++ [file]

private def command (file : String) (path : ByteArray) := fileCommand (some file) false none true (path := some path)

private theorem parsed (reverse : Bool) (file path : String) (plain : file.startsWith "-" = false)
    (literal : path.startsWith "@" = false) :
    textOptions start (args reverse file path) = pure (some (command file path.toUTF8)) := by
  cases reverse <;> parseFileOptions plain [args,command,literal]

/-- Successful joint assignment from the original precedes publication in either argv order.
    This equation deliberately leaves the source sufficiency of that assignment as a premise. -/
theorem fileOfAssignment (reverse : Bool) (src out : ByteArray) (file path : String) (ns : Names)
    (plain : file.startsWith "-" = false) (literal : path.startsWith "@" = false)
    (quiet : (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env)
    (read : SearchPath.readFile file env = .ok src wr)
    (header : Header.check src = .ok ()) (cache : cacheMarker src = false)
    (nonempty : path.toUTF8.isEmpty = false) (roots : pathNames? src true = .ok (some ns))
    (legacy : ns.filterMap (fun r => if r.1 == 15 then some r.2 else none) = [])
    (modern : ns.filterMap (fun r => if r.1 == 29 then some r.2 else none) = [])
    (assigned : jointPathFlags src ((insertName src 29 path.toUTF8 none).toOption.getD src) 29 path.toUTF8 none = .ok out)
    (shown : printPath? out = .ok (some path.toUTF8)) (diff : out ≠ src) :
    mainBytes ((args reverse file path).map String.toUTF8) w = writeResult file out wr := by
  change path.toByteArray.isEmpty = false at nonempty
  change jointPathFlags src ((insertName src 29 path.toByteArray none).toOption.getD src) 29 path.toByteArray none = .ok out at assigned
  change printPath? out = .ok (some path.toByteArray) at shown
  have noR := lookupAbsent ns 15 legacy
  have noP := lookupAbsent ns 29 modern
  simp only [beq_iff_eq] at legacy modern
  have act : fileEdit src (command file path.toUTF8) = pure (some out) := by
    simp [fileEdit,withHeader,afterInterpreterPrint,command,fileCommand,header,roots,noR,noP,legacy,modern,cache,
      nonempty,ResolutionCache.edit,IO.ofExcept,assigned,shown,diff,show ByteArray.empty.isEmpty = true from rfl]
  rw [singleQuiet _ (by cases reverse <;> rfl) file _ (parsed reverse file path plain literal) rfl rfl rfl quiet read]
  exact publishWrite _ (by rw [act]; rfl)
end OnceEntry
