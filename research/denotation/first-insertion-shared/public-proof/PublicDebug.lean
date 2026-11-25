import OneInput
import Editor.DynamicPrefixProof
import Batteries.Tactic.OpenPrivate

open Editor CommandLaw
open private Command options fileEdit Word Word.text from Main

private def debugCommand (file : String) : Command :=
  ({ inputs := #[Word.text file], addDebug := true } : CommandView).toCommand

/-- The ordinary quiet command publishes the predicted bytes. The same table reader
    sees one new row before every original row, so a real write is necessary. -/
theorem CommandLaw.debug_fromSource (file : String) (plain : file.startsWith "-" = false)
    (q : Dynamic.SourceCut src) (header : Header.check src = .ok ()) (head : q.xs = [])
    (absent : (q.xs++q.ys).any (·.1 == 21) = false) (permit : q.permits (21,0))
    (quiet : (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env)
    (read : Editor.SearchPath.readFile file env = .ok src wr) :
    main ["--add-debug-tag", file] w = writeResult file (q.output (21,0)) wr ∧
    Dynamic.prefixWords src = .ok q.ys ∧
    Dynamic.prefixWords (q.output (21,0)) = .ok ((21,0)::q.ys) ∧ q.output (21,0) ≠ src := by
  obtain ⟨edit, after⟩ := q.debug head absent permit
  have bound := Dynamic.word_bound (Header.format src)
  have before := (q.insert (21,0) (by decide) (by omega) (by omega)).1
  rw [head,List.nil_append] at before
  have changed : q.output (21,0) ≠ src := by
    intro eq
    rw [eq,before] at after
    have len := congrArg List.length (Except.ok.inj after)
    simp at len
  refine ⟨?_,before,after,changed⟩
  have act := singleQuiet ["--add-debug-tag",file] (by rfl) file (debugCommand file)
    (by parseFileOptions plain [debugCommand]) rfl rfl rfl quiet read
  rw [mainBytes_text] at act
  have body : fileEdit src (debugCommand file) = pure (some (q.output (21,0))) := by
    simp [fileEdit,debugCommand,header,edit,changed,bne,IO.ofExcept,ByteArray.isEmpty]
  exact act.trans (publishWrite _ (body ▸ pureIO _ _))

#print axioms CommandLaw.debug_fromSource
