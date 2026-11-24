import RemoveSource
open Editor CommandLaw
open private Word Word.text Word.bytes Word.write Command Command.mk CLI runWords options processWords readInput fileEdit from Main
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
namespace PathRemoval
def args (keep : Bool) (file : String) := (if keep then ["--no-clobber-old-sections"] else []) ++ ["--remove-rpath",file]
private def cmd (file : String) (keep debug : Bool) : Command :=
  Command.mk keep #[Word.text file] none none none debug false .empty false none false none false none
    false false {} false false false [] [] {} false true false none none []

private theorem single (k : Bool) (file : String) (plain : file.startsWith "-" = false) :
    main (args k file) = fileErrors (withEdit file (fun debug src => fileEdit src (cmd file k debug))) := by
  have opts : textOptions start (args k file) = pure (some (cmd file k false)) := by
    cases k <;> parseFileOptions plain [args,cmd]
  let action := withEdit file (fun debug src => fileEdit src (cmd file k debug))
  have nonempty : (args k file).isEmpty = false := by cases k <;> rfl
  have processed : processWords ((args k file).map Word.text) = (liftM action : CLI _) := by
    simp only [start,fileCommand,textOptions,Option.toArray,Option.map_none] at opts
    simp [processWords,nonempty,opts,action,readFileMode,Word.write,Word.bytes,cmd,
      ← Array.forIn_toList,List.forIn_cons,bind_assoc,readInput]
    iterate 3 congr 1
    funext level
    cases level <;> simp [← bind_pure_comp]
    all_goals repeat' (congr 1; funext x)
    all_goals rename_i out
    all_goals cases out <;> simp <;> rfl
  change runWords _ = fileErrors action
  simp only [runWords,processed,fileErrors]
  funext w
  simp only [bindIO,catchIO,baseLift,EIO.toBaseIO,ExceptT.run_liftM,← bind_pure_comp]
  cases action w <;> simp only [bindIO,baseLift] <;> rfl

theorem write (p : Plan src) (keep : Bool) (file : String)
    (plain : file.startsWith "-" = false) (header : Header.check src = .ok ())
    (paths : Dynamic.pathNames? src = .ok (some ns))
    (quiet : (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env)
    (read : SearchPath.readFile file env = .ok src t) :
    mainBytes ((args keep file).map String.toUTF8) w =
      writeResult file (Header.emit src [(p.atOffset,p.bytes)]) t := by
  rw [mainBytes_text,single _ _ plain,atRead _ (readFileMode_quiet quiet read)]
  apply publishWrite
  have action : ResolutionCache.edit src (fun _ => pure true) (Dynamic.remove · true []) = .ok (Header.emit src [(p.atOffset,p.bytes)]) := by
    simp [ResolutionCache.edit,p.uncached,p.result,bind,Except.bind,pure,Except.pure]
  obtain ⟨final,names,noTags⟩ := p.named
  cases keep <;> simp [cmd,fileEdit,header,paths,action,p.changed,IO.ofExcept,p.original,p.kept,
    names,noTags,← bind_pure_comp,bindIO,pureIO,bne,show ByteArray.empty.isEmpty = true from rfl]
end PathRemoval
