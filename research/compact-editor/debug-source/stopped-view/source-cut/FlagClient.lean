import FlagFile
import FlagMigration
import Batteries.Tactic.OpenPrivate
open Editor CommandLaw
open private debugLine from Main
namespace Historical
theorem noDefaultLib_mode (file : String) (plain : file.startsWith "-" = false)
    (q : Historical.ExistingFlag src) (head : Header.check src = .ok ())
    (read : ∀ d b t, readFileMode file w = .ok (d,b) t → b = src) (keep := false) :
    main (flagArgs file keep) w = (do
      try
        let (d,_) ← readFileMode file
        if d then debugLine (s!"writing {file}").toUTF8
        writeOutput file q.output
        return 0
      catch e => (← IO.getStderr).putStrLn s!"patchelf: {e}"; return 1 : IO UInt32) w ∧
    Dynamic.prefixWords q.output = .ok (Dynamic.flagWords (q.xs++[(0,q.terminal)])) ∧
    (Dynamic.prefixWords q.output).map (fun rs => (rs.findRev? (·.1 == Dynamic.flags1)).any
      (fun r => r.2 &&& Dynamic.nodeflib != 0)) = .ok true := by
  have result := CommandLaw.noDefaultLib_mode file plain q.focus head read keep
  rw [sameOutput] at result
  cases q; exact result

theorem noDefaultLib_existing (file : String) (plain : file.startsWith "-" = false)
    (q : Historical.ExistingFlag src) (head : Header.check src = .ok ())
    (quiet : (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env) (read : IO.FS.readBinFile file env = .ok src wr) (saved : writeOutput file q.output wr = .ok () t) (keep := false) :
    main (flagArgs file keep) w = .ok 0 t ∧
    Dynamic.prefixWords q.output = .ok (Dynamic.flagWords (q.xs++[(0,q.terminal)])) ∧
    (Dynamic.prefixWords q.output).map (fun rs => (rs.findRev? (·.1 == Dynamic.flags1)).any
      (fun r => r.2 &&& Dynamic.nodeflib != 0)) = .ok true := by
  have result := CommandLaw.noDefaultLib_existing file plain q.focus head quiet read saved keep
  rw [sameOutput] at result
  cases q; exact result

end Historical
