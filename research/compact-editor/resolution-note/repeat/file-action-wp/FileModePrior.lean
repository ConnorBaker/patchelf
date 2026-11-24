import ClearFile
import FlagFile
import Batteries.Tactic.OpenPrivate
open Editor CommandLaw
open private NameSet debugLine from Main
theorem afterReadExact (file : String) (out : ByteArray) (w) : writeMode file out w = (do
      try
        let (d,_) ← readFileMode file
        if d then debugLine (s!"writing {file}").toUTF8
        writeOutput file out
        return 0
      catch e => (← IO.getStderr).putStrLn s!"patchelf: {e}"; return 1 : IO UInt32) w := by
  simp only [writeMode,fileErrors,withEdit,storeEdit,catchIO,bindIO]
  cases h : readFileMode file w with
  | error => simp only; fileResult <;> split <;> rfl
  | ok pair t =>
    obtain ⟨d,b⟩ := pair
    simp [pureIO]
    cases d <;> simp only [Bool.false_eq_true, ite_true, ite_false, ← bind_pure_comp,bindIO,baseLift]
    · cases writeOutput file out t <;> fileResult <;> split <;> rfl
    · cases writeOutput file out (debugLine ((toString "writing ").toByteArray ++ (toString file).toByteArray) t).state <;> fileResult <;> split <;> rfl
theorem Prior.noDefaultLib_mode (file : String) (plain : file.startsWith "-" = false)
    (q : Dynamic.ExistingFlag src) (head : Header.check src = .ok ())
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
  simpa only [afterReadExact] using CommandLaw.noDefaultLib_mode file plain q head read keep
theorem Prior.clear_fixed_mode (file name : String) (plain : file.startsWith "-" = false)
    (literal : name.startsWith "@" = false) (head : Header.check src = .ok ())
    (version : SymbolVersion.named src = .ok (ver,rs)) (fixed : SymbolVersion.cleared rs [name.toUTF8] = rs)
    (read : ∀ debug b t, readFileMode file w = .ok (debug,b) t → b = src) :
    main ["--clear-symbol-version",name,file] w = (do
      try
        let (debug,_) ← readFileMode file
        if debug then debugLine (s!"writing {file}").toUTF8
        writeOutput file src
        return 0
      catch e => (← IO.getStderr).putStrLn s!"patchelf: {e}"; return 1 : IO UInt32) w := by
  simpa only [afterReadExact] using CommandLaw.clear_fixed_mode file name plain literal head version fixed read
