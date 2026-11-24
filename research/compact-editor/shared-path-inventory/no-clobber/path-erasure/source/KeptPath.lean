import NixFixup
open Editor CommandLaw
open private Command Word Word.text options fileEdit from Main
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
namespace KeptPath

private abbrev shrink (file : String) := fileCommand (some file) false none (keepOld := true) (shrinking := true)

/-- If the original sole RUNPATH already denotes the selected provider search, a quiet,
    flagged SHRINK completes after precisely that search without opening a writer. -/
theorem shrinkUnchanged (file : String) (eligible : ByteArray → Bool)
    (plain : file.startsWith "-" = false) (head : Header.check src = .ok ())
    (names : Dynamic.pathNames? src = .ok (some ns))
    (modern : Wheel.selected ns 29 = [old]) (legacy : Wheel.selected ns 15 = [])
    (fixed : SearchPath.shrink (m := Id) eligible old (Wheel.selected ns 1) [] = old)
    (quiet : (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env)
    (read : Editor.SearchPath.readFile file env = .ok src wr)
    (opened : NixFixup.Opened src (Recorded.answer eligible old (Wheel.selected ns 1) []).2 wr next) :
    mainBytes (["--no-clobber-old-sections","--shrink-rpath",file].map String.toUTF8) w = .ok 0 next := by
  have parsed : textOptions start ["--no-clobber-old-sections","--shrink-rpath",file] = pure (some (shrink file)) := by
    parseFileOptions plain [shrink]
  have found := Recorded.selected _ _ _ _ _ opened
  rw [fixed] at found
  have active := Wheel.selected_runpath modern
  dsimp only [Wheel.selected] at modern legacy found
  have step : fileEdit src (shrink file) wr = .ok none next := by
    simp [-List.getLast?_filterMap,-beq_iff_eq,shrink,fileCommand,fileEdit,head,names,active,modern,legacy,-bind_pure_comp,bindIO,pureIO,
      found,IO.ofExcept,show ByteArray.empty.isEmpty = true from rfl]
  rw [mainBytes_text,singleCommand _ rfl file false false none {} true none none parsed]
  rw [fileAction,atRead _ (readFileMode_quiet quiet read)]
  change publication file (fileEdit src (shrink file)) wr = _
  simp [-bind_pure_comp,publication,fileErrors,catchIO,bindIO,step,pureIO]

private theorem throwIO {α} (e : IO.Error) (w) : (throw e : IO α) w = .error e w := rfl

private abbrev erase (file : String) := fileCommand (some file) false none (keepOld := true) (removing := true)

private abbrev entries (ns : Dynamic.Names) := ns.filter (fun row => row.1 == 15 || row.1 == 29)

/-- Changed output from the flagged REMOVE command retains the original named string
    pool at its file offset, and the linked and named output has neither path tag. -/
theorem removed (file : String) (src out : ByteArray) (ns : Dynamic.Names) (pool : Header.Entry)
    (head : Header.check src = .ok ()) (names : Dynamic.pathNames? src = .ok (some ns))
    (origin : Section.namedEntry src ".dynstr".toByteArray = .ok pool)
    (plain : file.startsWith "-" = false)
    (quiet : (IO.getEnv "PATCHELF_DEBUG" : IO _) world = .ok none env)
    (read : Editor.SearchPath.readFile file env = .ok src w)
    (published : fileEdit src (erase file) w = .ok (some out) next) :
    mainBytes (["--no-clobber-old-sections","--remove-rpath",file].map String.toUTF8) world = writeResult file out next ∧
    pool.file.bytes out = pool.file.bytes src ∧
      ∃ after, Dynamic.pathNames? out = .ok (some after) ∧ entries after = [] := by
  refine ⟨?_,?_⟩
  · have parsed : textOptions start ["--no-clobber-old-sections","--remove-rpath",file] = pure (some (erase file)) := by
      parseFileOptions plain [erase]
    rw [mainBytes_text,singleCommand _ rfl file false false none {} true none none parsed,
      fileAction,atRead _ (readFileMode_quiet quiet read)]
    exact publishWrite _ published
  cases action : ResolutionCache.edit src (fun _ => pure true) (Dynamic.remove · true []) with
  | error e =>
    simp [erase,fileCommand,fileEdit,head,names,action,IO.ofExcept,← bind_pure_comp,bindIO,pureIO,throwIO,
      show ByteArray.empty.isEmpty = true from rfl] at published
  | ok changed =>
    by_cases same : changed = src
    · subst changed
      simp [erase,fileCommand,fileEdit,head,names,action,IO.ofExcept,← bind_pure_comp,bindIO,pureIO,throwIO,
        show ByteArray.empty.isEmpty = true from rfl] at published
    · cases final : Dynamic.pathNames? changed with
      | error e =>
        simp [erase,fileCommand,fileEdit,head,names,action,origin,same,final,IO.ofExcept,← bind_pure_comp,bindIO,pureIO,throwIO,bne,
          show ByteArray.empty.isEmpty = true from rfl] at published
        split at published <;> simp [bindIO,throwIO] at published
      | ok names' =>
        cases names' with
        | none =>
          simp [erase,fileCommand,fileEdit,head,names,action,origin,same,final,IO.ofExcept,← bind_pure_comp,bindIO,pureIO,throwIO,bne,
            show ByteArray.empty.isEmpty = true from rfl] at published
          split at published <;> simp [bindIO,throwIO] at published
        | some after =>
          by_cases fixed : pool.file.bytes changed = pool.file.bytes src <;> by_cases noTags : entries after = [] <;>
            simp [erase,fileCommand,fileEdit,head,names,action,origin,same,final,entries,IO.ofExcept,← bind_pure_comp,bindIO,pureIO,throwIO,bne,fixed,noTags,
              show ByteArray.empty.isEmpty = true from rfl] at published
          obtain ⟨rfl,_⟩ := published
          exact ⟨fixed,after,final,noTags⟩
end KeptPath
