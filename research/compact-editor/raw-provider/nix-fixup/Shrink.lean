import Slot
open Editor CommandLaw
open private Command Word Word.text options change from Main
set_option linter.unusedSimpArgs false

namespace NixFixup

private abbrev cmd (file : Option String) := fileCommand file false none false {} false false none none [] true

private theorem parsed (file : String) (plain : file.startsWith "-" = false) :
    textOptions start ["--shrink-rpath",file] = pure (some (cmd (some file))) := by
  unfold textOptions start cmd fileCommand
  simp only [List.map_cons,List.map_nil]
  rw [options]; simp only; rw [options]
  · simp [options,Option.toArray]
  all_goals intros; cases (by assumption : Word.text file = _); revert plain; decide +kernel

def probe (src old dep : ByteArray) :=
  SearchPath.shrink (fun p => SearchPath.provider src p none) old [dep] [] none

theorem publish (file text : String) (plain : file.startsWith "-" = false)
    (head : Header.check src = .ok ()) (names : Dynamic.pathNames? src = .ok (some [(1,dep),(29,old)]))
    (different : old ≠ text.toUTF8) (uncached : Dynamic.cacheMarker src = false)
    (edited : Dynamic.edit src (Dynamic.setSearchPath false text.toUTF8) none = .ok out) (changed : out ≠ src)
    (quiet : (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env)
    (read : IO.FS.readBinFile file env = .ok src wr)
    (selected : probe src old dep wr = .ok text.toUTF8 next) :
    mainBytes (["--shrink-rpath",file].map String.toUTF8) w = (do
      try writeOutput file out; return 0
      catch e => (← IO.getStderr).putStrLn s!"patchelf: {e}"; return 1 : IO UInt32) next := by
  have step : change src (cmd (some file)) wr = .ok out next := by
    change old ≠ text.toByteArray at different
    change Dynamic.edit src (Dynamic.setSearchPath false text.toByteArray) none = .ok out at edited
    unfold probe at selected
    simp [cmd,change,fileCommand,head,names,-bind_pure_comp,bindIO,pureIO,selected,
      different,uncached,ResolutionCache.edit,edited,IO.ofExcept,bne,show ByteArray.empty.isEmpty = true from rfl]
    all_goals rfl
  rw [mainBytes_text,singleCommand _ rfl file false false none {} false none none (parsed file plain)]
  change change src (fileCommand (some file) false none false {} false false none none [] true) wr = .ok out next at step
  simp [fileErrors,fileAction,catchIO,bindIO,readFileMode_quiet quiet read,step,pureIO,changed,bne]
  simp only [← bind_pure_comp,bindIO]
  cases writeOutput file out next <;> fileResult

def Result (src out : ByteArray) (text : String) : Prop :=
  Fit.Published src out text ∧ ∃ old dep,
    Dynamic.pathNames? src = .ok (some [(1,dep),(29,old)]) ∧
    ∀ (file : String) w env wr next, file.startsWith "-" = false →
      (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env → IO.FS.readBinFile file env = .ok src wr →
      probe src old dep wr = .ok text.toUTF8 next →
      mainBytes (["--shrink-rpath",file].map String.toUTF8) w = (do
        try writeOutput file out; return 0
        catch e => (← IO.getStderr).putStrLn s!"patchelf: {e}"; return 1 : IO UInt32) next

def qualify (src : ByteArray) (text : String) : Except String {out // Result src out text} := do
  let ⟨out,action,published⟩ ← Fit.qualifiedAction src text
  if owners : (Dynamic.pathNames? src).toOption = (Dynamic.pathNames? src true).toOption then
    return ⟨out,by
      obtain ⟨head,cache,edit,old,dep,names,different⟩ := action
      have named : Dynamic.pathNames? src = .ok (some [(1,dep),(29,old)]) := by
        cases h : Dynamic.pathNames? src <;> simp_all [Except.toOption]
      obtain ⟨_,_,_,_,visible,_⟩ := published.2.2.1
      have changed : out ≠ src := by
        intro eq; rw [eq,names] at visible
        simp at visible
        exact different visible.2
      refine ⟨published,old,dep,named,?_⟩
      intro file w env wr next plain quiet read chosen
      exact publish file text plain head (named) different cache edit changed quiet read chosen⟩
  else throw "SHRINK requires named pool ownership"

end NixFixup
