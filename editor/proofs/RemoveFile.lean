import RemoveSource
open Editor CommandLaw
open private Word Word.text Word.bytes Word.write Command Command.mk CLI runWords options processWords readInput fileEdit from Main
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
namespace PathRemoval
def args (keep : Bool) (file : String) := (if keep then ["--no-clobber-old-sections"] else []) ++ ["--remove-rpath",file]
private abbrev cmd (file : String) (keep debug : Bool) :=
  fileCommand (some file) false none (keepOld := keep) (debug := debug) (removing := true)

private theorem parsed (k : Bool) (file : String) (plain : file.startsWith "-" = false) :
    textOptions start (args k file) = pure (some (cmd file k false)) := by
  cases k <;> parseFileOptions plain [args,cmd]

def Published (p : Plan src) : Prop := ∀ (keep : Bool) (file : String) {ns w env t},
    file.startsWith "-" = false → Header.check src = .ok () →
    Dynamic.pathNames? src = .ok (some ns) →
    (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env →
    SearchPath.readFile file env = .ok src t →
    mainBytes ((args keep file).map String.toUTF8) w =
      writeResult file (Header.emit src [(p.atOffset,p.bytes)]) t

theorem write (p : Plan src) : Published p := by
  intro keep file ns w env t plain header paths quiet read
  rw [mainBytes_text,singleCommand _ (by cases keep <;> rfl) file false false none {} keep none none (parsed _ _ plain),fileAction,atRead _ (readFileMode_quiet quiet read)]
  apply publishWrite
  have action : ResolutionCache.edit src (fun _ => pure true) (Dynamic.remove · true []) = .ok (Header.emit src [(p.atOffset,p.bytes)]) := by
    simp [ResolutionCache.edit,p.uncached,p.result,bind,Except.bind,pure,Except.pure]
  obtain ⟨final,names,noTags⟩ := p.named
  cases keep <;> simp [fileCommand,cmd,fileEdit,header,paths,action,p.changed,IO.ofExcept,p.original,p.kept,
    names,noTags,← bind_pure_comp,bindIO,pureIO,bne,show ByteArray.empty.isEmpty = true from rfl]

def fromOriginal (src : ByteArray) : Option {p : Plan src // Published p} :=
  (construct src).map fun p => ⟨p,write p⟩
end PathRemoval
