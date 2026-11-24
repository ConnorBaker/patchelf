import ClearFile
import FlagFile
open Editor CommandLaw

private def report (e : IO.Error) : IO UInt32 := do
  (← IO.getStderr).putStrLn s!"patchelf: {e}"
  return 1

private theorem denied {src out : ByteArray} (file : String)
    (opened : readFileMode file w = .ok (false,src) wr)
    (failed : writeOutput file out wr = .error e t) :
    writeMode file out w = report e t := by
  simp [-bind_pure_comp,writeMode,fileErrors,withEdit,storeEdit,catchIO,bindIO,pureIO,opened,failed,report]

/-- On this original file setting NODEFLIB changes bytes. The first writer error is reported at its actual world. -/
example (q : Dynamic.ExistingFlag src) (file : String) (keep : Bool) (plain : file.startsWith "-" = false)
    (head : Header.check src = .ok ()) (quiet : (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env)
    (read : SearchPath.readFile file env = .ok src wr) (failed : writeOutput file q.output wr = .error e t) :
    main (flagArgs file keep) w = report e t := by
  have opened := readFileMode_quiet quiet read
  exact (noDefaultLib_mode file plain q head (w := w) (by intro d b t h; rw [opened] at h; cases h; rfl) keep).1.trans
    (denied file opened failed)

/-- Nonempty unsuccessful symbol lookup still writes and can return the same writer error. -/
example (file name : String) (plain : file.startsWith "-" = false) (literal : name.startsWith "@" = false)
    (head : Header.check src = .ok ()) (version : SymbolVersion.named src = .ok (ver,rs))
    (fixed : SymbolVersion.cleared rs [name.toUTF8] = rs)
    (quiet : (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env)
    (read : SearchPath.readFile file env = .ok src wr) (failed : writeOutput file src wr = .error e t) :
    main ["--clear-symbol-version",name,file] w = report e t := by
  have opened := readFileMode_quiet quiet read
  exact (clear_fixed_mode file name plain literal head version fixed (w := w)
    (by intro d b t h; rw [opened] at h; cases h; rfl)).trans (denied file opened failed)
