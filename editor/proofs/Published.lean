import OneInput
import Snapshot
open Editor Editor.ResolutionSearch
open private Command Command.mk options fileEdit readInput debugLine from Main

theorem Editor.ResolutionCache.build_same
    (sn : Snapshot P ns hint readable) (hn : Dynamic.namedNames? src = .ok (some ns))
    (hr : resolve (m := Id) hint readable ns = .ok desc)
    (hi : ResolutionNote.inspect src = .ok ⟨some (some desc),[desc]⟩) (pg : Option Nat)
    (trace : Option (ByteArray → IO Unit) := none) (logs : ∀ l ∈ trace, ∀ b, Observes P (l b) () := by simp) :
    Observes P (build src pg trace) src := by
  simp only [build, buildWith, hn, IO.ofExcept,pure_bind]
  apply Observes.bind (g := fun _ => src) (hr ▸ sn.observed trace logs)
  cases trace with
  | none => simp only [ResolutionNote.publish_same pg hi,pure_bind]; exact .pure
  | some l =>
    simp [ResolutionNote.publish_same pg hi]
    exact (logs l rfl _).bind (g := fun _ => src) (Observes.pure (a := src))

private theorem optsCache (file : String) (plain : file.startsWith "-" = false) :
    CommandLaw.textOptions (CommandLaw.fileCommand none false none) ["--build-resolution-cache",file] = pure (some (CommandLaw.fileCommand (some file) true none)) := by
  parseFileOptions plain []
theorem CommandLaw.build_mode
    (sn : Snapshot P ns hint readable) (hn : Dynamic.namedNames? src = .ok (some ns))
    (hr : resolve (m := Id) hint readable ns = .ok desc)
    (hi : ResolutionNote.inspect src = .ok ⟨some (some desc),[desc]⟩)
    (file : String) (plain : file.startsWith "-" = false)
    (read : readFileMode file w = .ok (d,src) w') (hw : P w') (head : Header.check src = .ok ())
    (log : d = true → ∀ b, Observes P (liftM (debugLine b)) ()) :
    ∃ t, main ["--build-resolution-cache",file] w = .ok 0 t ∧ P t := by
  let trace : Option (ByteArray → IO Unit) := if d then some (fun b => liftM (debugLine b)) else none
  have logs : ∀ l ∈ trace, ∀ b, Observes P (l b) () := by
    cases d <;> simp_all [trace]
  obtain ⟨t,he,ht⟩ := ResolutionCache.build_same sn hn hr hi none trace logs w' hw
  have ac : fileEdit src (fileCommand (some file) true none false {} d) = (do
      let out ← ResolutionCache.build src none trace
      return if out != src then some out else none) := by
    cases d <;> simp [trace,fileEdit,fileCommand,head,IO.ofExcept,ByteArray.isEmpty]
  refine ⟨t,?_,ht⟩
  rw [singleMode _ rfl file true false none {} (optsCache file plain)]
  simp only [fileErrors,fileAction,withEdit,storeEdit,catchIO,bindIO,read,ac,he]
  simp
  rfl

theorem CommandLaw.build_same
    (sn : Snapshot P ns hint readable) (hn : Dynamic.namedNames? src = .ok (some ns))
    (hr : resolve (m := Id) hint readable ns = .ok desc)
    (hi : ResolutionNote.inspect src = .ok ⟨some (some desc),[desc]⟩)
    (file : String) (plain : file.startsWith "-" = false) (quiet : (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env) (read : Editor.SearchPath.readFile file env = .ok src w')
    (hw : P w') (head : Header.check src = .ok ()) :
    ∃ t, main ["--build-resolution-cache",file] w = .ok 0 t ∧ P t := by
  exact build_mode sn hn hr hi file plain (readFileMode_quiet quiet read) hw head (by intro h; contradiction)

theorem CommandLaw.build_deferred
    (dirs : ∀ d ∈ directories ns, d[0]? != some 47 || d.data.contains 36)
    (hn : Dynamic.namedNames? src = .ok (some ns))
    (hr : resolve (m := Id) (fun _ => true) (fun _ => false) ns = .ok desc)
    (hi : ResolutionNote.inspect src = .ok ⟨some (some desc),[desc]⟩)
    (file : String) (plain : file.startsWith "-" = false)
    (quiet : (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env) (read : Editor.SearchPath.readFile file env = .ok src w') (head : Header.check src = .ok ()) :
    main ["--build-resolution-cache",file] w = .ok 0 w' := by
  obtain ⟨_, h, rfl⟩ := CommandLaw.build_same (Snapshot.deferred (P := (· = w')) dirs)
    hn hr hi file plain quiet read rfl head
  exact h

/-- A never-failing diagnostic may advance the IO world. The cache command still
    succeeds in either environment when each source directory defers at runtime. -/
theorem CommandLaw.build_deferred_mode
    (dirs : ∀ d ∈ directories ns, d[0]? != some 47 || d.data.contains 36)
    (hn : Dynamic.namedNames? src = .ok (some ns))
    (hr : resolve (m := Id) (fun _ => true) (fun _ => false) ns = .ok desc)
    (hi : ResolutionNote.inspect src = .ok ⟨some (some desc),[desc]⟩)
    (file : String) (plain : file.startsWith "-" = false)
    (read : readFileMode file w = .ok (d,src) w') (head : Header.check src = .ok ()) :
    ∃ t, main ["--build-resolution-cache",file] w = .ok 0 t := by
  obtain ⟨t,done,_⟩ := build_mode (Snapshot.deferred (P := fun _ => True) dirs) hn hr hi file plain read trivial head (by
    intro _ b s _
    change ∃ t, BaseIO.toEIO (debugLine b) s = .ok () t ∧ True
    unfold BaseIO.toEIO
    cases debugLine b s with | mk u t => cases u; exact ⟨t,rfl,trivial⟩)
  exact ⟨t,done⟩
