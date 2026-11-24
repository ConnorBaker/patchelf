import OneInput
open Editor CommandLaw
open private options argument change from Main
set_option linter.unusedSimpArgs false
namespace Fit

def argv (keep : Bool) (file path : String) :=
  (if keep then ["--no-clobber-old-sections"] else []) ++ ["--set-rpath",path,file]

private theorem parsed (keep : Bool) (file path : String) (plain : file.startsWith "-" = false)
    (literal : path.startsWith "@" = false) :
    options start (argv keep file path) =
      pure (some (fileCommand (some file) false none false {} false keep none (some path.toByteArray))) := by
  suffices options (fileCommand none false none false {} false keep) ["--set-rpath",path,file] =
      pure (some (fileCommand (some file) false none false {} false keep none (some path.toByteArray))) by
    cases keep <;> exact this
  unfold fileCommand
  rw [options]
  simp only [argument,literal,Bool.false_eq_true,ite_false,pure_bind]
  rw [options]
  · simp [options,Option.toArray,plain]
  all_goals intros; subst file; revert plain; decide +kernel

theorem publish (keep : Bool) (file path : String) (plain : file.startsWith "-" = false)
    (literal : path.startsWith "@" = false) (head : Header.check src = .ok ())
    (names : Dynamic.pathNames? src = .ok (some [(1,provider),(29,old)])) (newName : old ≠ path.toByteArray)
    (uncached : Dynamic.cacheMarker src = false) (owner : keep = true → ∃ strtab, Section.namedEntry src ".dynstr".toByteArray = .ok strtab)
    (set : Dynamic.edit src (Dynamic.setSearchPath false path.toByteArray) none keep = .ok out) (changed : out ≠ src)
    (quiet : (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env)
    (read : IO.FS.readBinFile file env = .ok src wr) :
    main (argv keep file path) w = (do
      try writeOutput file out; return 0
      catch e => (← IO.getStderr).putStrLn s!"patchelf: {e}"; return 1 : IO UInt32) wr := by
  have action : change src (fileCommand (some file) false none false {} false keep none (some path.toByteArray)) =
      pure out := by
    cases keep
    · simp [change,fileCommand,head,names,uncached,newName,changed,ResolutionCache.edit,set,
        IO.ofExcept,bne,show ByteArray.empty.isEmpty = true from rfl]
    · obtain ⟨_,owner⟩ := owner rfl
      simp [change,fileCommand,head,names,uncached,newName,changed,ResolutionCache.edit,set,owner,
        IO.ofExcept,bne,show ByteArray.empty.isEmpty = true from rfl]
  rw [singleCommand _ (by cases keep <;> rfl) file false false none {} keep none (some path.toByteArray)
    (parsed keep file path plain literal)]
  simp [catchIO,bindIO,readFileMode_quiet quiet read,action,pureIO,changed,bne]
/-- Any reported write error still follows the actual CLI handler at the post-read world. -/
def FileEffect (src out path old : ByteArray) : Prop :=
  ∀ (file text : String) (provider : ByteArray) w env wr, file.startsWith "-" = false →
    text.startsWith "@" = false → text.toByteArray = path → Header.check src = .ok () →
    Dynamic.pathNames? src = .ok (some [(1,provider),(29,old)]) →
    (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env → IO.FS.readBinFile file env = .ok src wr →
    main (argv false file text) w = (do
      try writeOutput file out; return 0
      catch e => (← IO.getStderr).putStrLn s!"patchelf: {e}"; return 1 : IO UInt32) wr
end Fit
