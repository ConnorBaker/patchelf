import OneInput
import Editor.DynamicPrefixProof
import Batteries.Tactic.OpenPrivate
open Editor CommandLaw
open private Command options fileEdit readInput debugLine from Main

def CommandLaw.flagArgs (file : String) (keep : Bool) :=
  (if keep then ["--no-clobber-old-sections"] else []) ++ ["--no-default-lib",file]

private theorem parsedFlag (keep : Bool) (file : String) (plain : file.startsWith "-" = false) :
    CommandLaw.textOptions start (flagArgs file keep) = pure (some (fileCommand (some file) false none true {} false keep)) := by
  cases keep <;> parseFileOptions plain [flagArgs]

theorem CommandLaw.noDefaultLib_mode (file : String) (plain : file.startsWith "-" = false)
    (q : Dynamic.ExistingFlag src) (head : Header.check src = .ok ())
    (read : ∀ d b t, readFileMode file w = .ok (d,b) t → b = src) (keep := false) :
    main (flagArgs file keep) w = writeMode file q.output w ∧
    Dynamic.prefixWords q.output = .ok (Dynamic.flagWords (q.xs++[(0,q.terminal)])) ∧
    (Dynamic.prefixWords q.output).map (fun rs => (rs.findRev? (·.1 == Dynamic.flags1)).any
      (fun r => r.2 &&& Dynamic.nodeflib != 0)) = .ok true := by
  obtain ⟨flag,changed,words⟩ := Dynamic.noDefaultLib_existing q keep
  refine ⟨?_,words,?lastFlag⟩
  case lastFlag => rw [words]; exact congrArg Except.ok q.effective
  have ac (d : Bool) : fileEdit src (fileCommand (some file) false none true {} d keep) = pure (some q.output) := by
    cases d <;> cases keep <;> simp [fileEdit,fileCommand,head,flag,changed,bne,IO.ofExcept,ByteArray.isEmpty]
  rw [singleCommand _ (by cases keep <;> rfl) file false true none {} keep none none (parsedFlag keep file plain)]
  exact withWrite file _ read ac

theorem CommandLaw.noDefaultLib_existing (file : String) (plain : file.startsWith "-" = false)
    (q : Dynamic.ExistingFlag src) (head : Header.check src = .ok ())
    (quiet : (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env) (read : Editor.SearchPath.readFile file env = .ok src wr) (saved : writeOutput file q.output wr = .ok () t) (keep := false) :
    main (flagArgs file keep) w = .ok 0 t ∧
    Dynamic.prefixWords q.output = .ok (Dynamic.flagWords (q.xs++[(0,q.terminal)])) ∧
    (Dynamic.prefixWords q.output).map (fun rs => (rs.findRev? (·.1 == Dynamic.flags1)).any
      (fun r => r.2 &&& Dynamic.nodeflib != 0)) = .ok true := by
  have opened := readFileMode_quiet quiet read
  obtain ⟨act,rest⟩ := noDefaultLib_mode file plain q head (w := w) (by
    intro d b t h; rw [opened] at h; cases h; rfl) keep
  refine ⟨act.trans ?_,rest⟩
  simp [-bind_pure_comp,writeMode,fileErrors,catchIO,bindIO,opened,saved,pureIO]
