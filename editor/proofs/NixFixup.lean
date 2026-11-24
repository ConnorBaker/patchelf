import Recorded
import Compound
import Slot
open Editor CommandLaw Header Dynamic
open private Command Word Word.text options fileEdit from Main
set_option linter.unusedSimpArgs false

namespace NixFixup

private abbrev cmd (file : Option String) := fileCommand file false none false {} false false none none [] (shrinking := true)

private theorem parsed (file : String) (plain : file.startsWith "-" = false) :
    textOptions start ["--shrink-rpath",file] = pure (some (cmd (some file))) := by
  unfold textOptions start cmd fileCommand
  simp only [List.map_cons,List.map_nil]
  rw [options]; simp only; rw [options]
  · simp [options,Option.toArray]
  all_goals intros; cases (by assumption : Word.text file = _); revert plain; decide +kernel

def probe (src old dep : ByteArray) :=
  SearchPath.shrink (fun p => SearchPath.provider src p none) old [dep] [] none

def fileResultAt (file : String) (src out : ByteArray) : IO UInt32 :=
  if out == src then pure 0 else writeResult file out

theorem publishWith (file : String)
    (plain : file.startsWith "-" = false) (head : check src = .ok ())
    (names : pathNames? src = .ok (some ns)) (single : Wheel.selected ns 29 = [old])
    (legacy : Wheel.selected ns 15 = [])
    (result : (old = target ∧ out = src) ∨
      (old ≠ target ∧ cacheMarker src = false ∧ Dynamic.edit src (Dynamic.setSearchPath false target) = .ok out ∧ out ≠ src))
    (quiet : (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env) (read : IO.FS.readBinFile file env = .ok src wr)
    (search : SearchPath.shrink (fun p => SearchPath.provider src p none) old (Wheel.selected ns 1) [] none wr =
      .ok target next) : mainBytes (["--shrink-rpath",file].map String.toUTF8) w = fileResultAt file src out next := by
  rw [mainBytes_text,singleCommand _ rfl file false false none {} false none none (parsed file plain)]
  have active := Wheel.selected_runpath single
  dsimp only [Wheel.selected] at single legacy search
  rcases result with ⟨ident,unchanged⟩ | ⟨diff,cache,edited,different⟩
  · subst out target
    have step : fileEdit src (cmd (some file)) wr = .ok none next := by
      simp [-List.getLast?_filterMap,-beq_iff_eq,cmd,fileEdit,fileCommand,head,names,active,single,legacy,
        -bind_pure_comp,bindIO,pureIO,search,IO.ofExcept,show ByteArray.empty.isEmpty = true from rfl]
    change fileEdit src (fileCommand (some file) false none false {} false false none none [] (shrinking := true)) wr = .ok none next at step
    simp [-bind_pure_comp,fileResultAt,fileErrors,catchIO,fileAction,bindIO,readFileMode_quiet quiet read,step,pureIO]
  · have step : fileEdit src (cmd (some file)) wr = .ok (some out) next := by
      simp [-List.getLast?_filterMap,-beq_iff_eq,cmd,fileEdit,fileCommand,head,names,active,single,legacy,
        -bind_pure_comp,bindIO,pureIO,search,diff,cache,edited,ResolutionCache.edit,IO.ofExcept,bne,different,
        show ByteArray.empty.isEmpty = true from rfl]
    change fileEdit src (fileCommand (some file) false none false {} false false none none [] (shrinking := true)) wr = .ok (some out) next at step
    rw [fileResultAt,ite_eq_right (by simpa using different)]
    apply writeResult_of
    simp [-bind_pure_comp,fileAction,bindIO,readFileMode_quiet quiet read,step,pureIO]

theorem publish (file text : String) (plain : file.startsWith "-" = false)
    (head : Header.check src = .ok ()) (names : Dynamic.pathNames? src = .ok (some (Fit.ordered rev dep old)))
    (different : old ≠ text.toUTF8) (uncached : Dynamic.cacheMarker src = false)
    (edited : Dynamic.edit src (Dynamic.setSearchPath false text.toUTF8) none = .ok out) (changed : out ≠ src)
    (quiet : (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env)
    (read : IO.FS.readBinFile file env = .ok src wr)
    (selected : probe src old dep wr = .ok text.toUTF8 next) :
    mainBytes (["--shrink-rpath",file].map String.toUTF8) w = CommandLaw.writeResult file out next := by
  have dependency : Wheel.selected (Fit.ordered rev dep old) 1 = [dep] := by cases rev <;> rfl
  have runpath : Wheel.selected (Fit.ordered rev dep old) 29 = [old] := by cases rev <;> rfl
  have legacy : Wheel.selected (Fit.ordered rev dep old) 15 = [] := by cases rev <;> rfl
  simpa only [fileResultAt,beq_iff_eq,changed,ite_false] using
    (publishWith file plain head names runpath legacy (.inr ⟨different,uncached,edited,changed⟩) quiet read
      (by rw [dependency]; exact selected))

def probes (eligible : ByteArray → Bool) (name : ByteArray) (pending : Bool) (dirs : List ByteArray) : List Probe :=
  (Recorded.answerMDirs (m := Id) eligible () dirs (if pending then [name] else []) []).2.2

theorem selected (src old dep : ByteArray) (eligible : ByteArray → Bool) {w next}
    (reads : Opened src (probes eligible dep true (SearchPath.components old true)) w next) :
    probe src old dep w = .ok (SearchPath.shrink (m := Id) eligible old [dep] []) next :=
  Recorded.selected src old eligible [dep] [] reads

structure Publication (src : ByteArray) (eligible : ByteArray → Bool) where
  reversed : Bool
  dependency : ByteArray
  originalPath : ByteArray
  target : String
  output : ByteArray
  names : Dynamic.pathNames? src = .ok (some (Fit.ordered reversed dependency originalPath))
  path : target.toUTF8 = SearchPath.shrink (m := Id) eligible originalPath [dependency] []
  retained : Fit.OrderedPublished reversed src output target
  file : ∀ (name : String) w env wr next, name.startsWith "-" = false →
    (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env → IO.FS.readBinFile name env = .ok src wr →
    Opened src (probes eligible dependency true (SearchPath.components originalPath true)) wr next →
    mainBytes (["--shrink-rpath",name].map String.toUTF8) w = CommandLaw.writeResult name output next

/-- Compute the fitting output using the original file and the supplied provider answers. -/
def fromOriginal (src : ByteArray) (eligible : ByteArray → Bool) : Except String (Publication src eligible) := do
  let construct (rev : Bool) dep old (names : Dynamic.pathNames? src = .ok (some (Fit.ordered rev dep old))) : Except String (Publication src eligible) := do
    let path := SearchPath.shrink (m := Id) eligible old [dep] []
    let target := (String.fromUTF8? path).getD ""
    if spelling : target.toUTF8 = path then
      let ⟨out,action,pub⟩ ← Fit.qualifiedAction rev src target
      if same : (Dynamic.pathNames? src true).toOption = some (some (Fit.ordered rev dep old)) then
        return ⟨rev,dep,old,target,out,names,spelling,pub,by
          obtain ⟨head,cache,edit,changed,prev,provider,named,diff⟩ := action
          rw [named] at same
          have eq : provider = dep ∧ prev = old := by cases rev <;> simp [Fit.ordered,Except.toOption] at same <;> first | exact same | exact ⟨same.2,same.1⟩
          obtain ⟨rfl,rfl⟩ := eq
          intro file w env wr next plain quiet read opened
          apply publish (rev := rev) file target plain head names diff cache edit changed quiet read
          rw [spelling]; exact selected src prev provider eligible opened⟩
      else throw "named pool disagrees with original mapped dependency or path"
    else throw "selected path is not UTF-8"
  match h : Dynamic.pathNames? src with
  | .ok (some [(1,dep),(29,old)]) => construct false dep old h
  | .ok (some [(29,old),(1,dep)]) => construct true dep old h
  | _ => throw "requires one NEEDED and one RUNPATH"

end NixFixup
