import OneInput
open Editor CommandLaw
open private options argument change Word Word.text from Main
set_option linter.unusedSimpArgs false
namespace Fit

abbrev ordered (reversed : Bool) (dependency path : α) : List (Nat × α) :=
  if reversed then [(29,path),(1,dependency)] else [(1,dependency),(29,path)]

def argv (keep : Bool) (file path : String) :=
  (if keep then ["--no-clobber-old-sections"] else []) ++ ["--set-rpath",path,file]

private theorem parsed (keep : Bool) (file path : String) (plain : file.startsWith "-" = false)
    (literal : path.startsWith "@" = false) :
    textOptions start (argv keep file path) =
      pure (some (fileCommand (some file) false none false {} false keep none (some path.toByteArray))) := by
  suffices textOptions (fileCommand none false none false {} false keep) ["--set-rpath",path,file] =
      pure (some (fileCommand (some file) false none false {} false keep none (some path.toByteArray))) by
    cases keep <;> exact this
  simp only [textOptions,List.map_cons,List.map_nil]
  unfold fileCommand
  rw [options]
  simp only [argument,literal,Bool.false_eq_true,ite_false,pure_bind]
  rw [options]
  · simp [options,Option.toArray]
  all_goals intros; cases (by assumption : Word.text file = _); revert plain; decide +kernel

theorem publish {reversed : Bool} (keep : Bool) (file path : String) (plain : file.startsWith "-" = false)
    (literal : path.startsWith "@" = false) (head : Header.check src = .ok ())
    (names : Dynamic.pathNames? src true = .ok (some (ordered reversed provider old))) (newName : old ≠ path.toByteArray)
    (uncached : Dynamic.cacheMarker src = false) (owner : keep = true → ∃ strtab, Section.namedEntry src ".dynstr".toByteArray = .ok strtab)
    (printed : Dynamic.printPath? out = .ok (some path.toUTF8))
    (set : Dynamic.edit src (Dynamic.setSearchPath false path.toByteArray) none keep = .ok out) (changed : out ≠ src)
    (quiet : (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env)
    (read : IO.FS.readBinFile file env = .ok src wr) :
    mainBytes ((argv keep file path).map String.toUTF8) w = (do
      try writeOutput file out; return 0
      catch e => (← IO.getStderr).putStrLn s!"patchelf: {e}"; return 1 : IO UInt32) wr := by
  have action : change src (fileCommand (some file) false none false {} false keep none (some path.toByteArray)) =
      pure out := by
    cases keep
    · cases reversed <;> simp [change,fileCommand,ordered,printed,head,names,uncached,newName,changed,ResolutionCache.edit,set,
        IO.ofExcept,bne,show ByteArray.empty.isEmpty = true from rfl]
    · obtain ⟨_,owner⟩ := owner rfl
      cases reversed <;> simp [change,fileCommand,ordered,printed,head,names,uncached,newName,changed,ResolutionCache.edit,set,owner,
        IO.ofExcept,bne,show ByteArray.empty.isEmpty = true from rfl]
  rw [mainBytes_text,singleCommand _ (by cases keep <;> rfl) file false false none {} keep none (some path.toByteArray)
    (parsed keep file path plain literal)]
  simp [fileErrors,fileAction,catchIO,bindIO,readFileMode_quiet quiet read,action,pureIO,changed,bne]
  simp only [← bind_pure_comp,bindIO]
  cases writeOutput file out wr <;> fileResult
/-- Any reported write error still follows the actual CLI handler at the post-read world. -/
def FileEffect (src out path old : ByteArray) : Prop :=
  ∀ (file text : String) (provider : ByteArray) w env wr, file.startsWith "-" = false →
    text.startsWith "@" = false → text.toByteArray = path → Header.check src = .ok () →
    Dynamic.pathNames? src true = .ok (some [(1,provider),(29,old)]) →
    Dynamic.printPath? out = .ok (some path) →
    (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env → IO.FS.readBinFile file env = .ok src wr →
    mainBytes ((argv false file text).map String.toUTF8) w = (do
      try writeOutput file out; return 0
      catch e => (← IO.getStderr).putStrLn s!"patchelf: {e}"; return 1 : IO UInt32) wr
end Fit
