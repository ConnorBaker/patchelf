import Slot
open Editor CommandLaw
open private Command Word Word.text options change from Main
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

theorem publish (file text : String) (plain : file.startsWith "-" = false)
    (head : Header.check src = .ok ()) (names : Dynamic.pathNames? src = .ok (some (Fit.ordered rev dep old)))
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
    cases rev <;> simp [cmd,change,fileCommand,Fit.ordered,head,names,-bind_pure_comp,bindIO,pureIO,selected,
      different,uncached,ResolutionCache.edit,edited,IO.ofExcept,bne,show ByteArray.empty.isEmpty = true from rfl]
    all_goals rfl
  rw [mainBytes_text,singleCommand _ rfl file false false none {} false none none (parsed file plain)]
  change change src (fileCommand (some file) false none false {} false false none none [] (shrinking := true)) wr = .ok out next at step
  simp [fileErrors,fileAction,catchIO,bindIO,readFileMode_quiet quiet read,step,pureIO,changed,bne]
  simp only [← bind_pure_comp,bindIO]
  cases writeOutput file out next <;> fileResult

abbrev Probe := ByteArray × Bool

/-- Predict just the provider calls made for the outstanding dependency. -/
def probes (eligible : ByteArray → Bool) (name : ByteArray) : Bool → List ByteArray → List Probe
  | false, _ | _, [] => []
  | true, d :: ds =>
    if d[0]? = some 47 then
      let path := d.push 47 ++ name
      (path, eligible path) :: probes eligible name (!(eligible path)) ds
    else probes eligible name true ds

/-- The predicted values must be supplied by real provider reads, in order. -/
inductive Opened (src : ByteArray) : List Probe → Void IO.RealWorld → Void IO.RealWorld → Prop
  | nil : Opened src [] w w
  | cons : SearchPath.provider src p none w = .ok value one → Opened src qs one next →
      Opened src ((p,value)::qs) w next

private theorem idBind (a : Id α) (f : α → Id β) : a >>= f = f a := rfl
private theorem idPure (a : α) : (pure a : Id α) = a := rfl

theorem selected (src old dep : ByteArray) (eligible : ByteArray → Bool) {w next}
    (reads : Opened src (probes eligible dep true (SearchPath.components old true)) w next) :
    probe src old dep w = .ok (SearchPath.shrink (m := Id) eligible old [dep] []) next := by
  simp only [probe,SearchPath.shrink,List.isEmpty_nil,Bool.true_or,Bool.not_true,Bool.false_eq_true,ite_false,
    Bool.true_and,ite_true]
  generalize hds : SearchPath.components old true = ds at *
  generalize hc : (#[] : Array ByteArray) = kept
  clear hds hc
  generalize h : [dep] = ns
  have admissible : ns = [] ∨ ns = [dep] := .inr h.symm
  have original : Opened src (probes eligible dep (!ns.isEmpty) ds) w next := by simpa [←h] using reads
  clear h reads
  induction ds generalizing ns kept w with
  | nil =>
    rcases admissible with rfl | rfl <;> simp [probes] at original <;> cases original <;>
      simp [List.forIn_nil,-bind_pure_comp,bindIO,pureIO] <;> split <;> rfl
  | cons d ds ih =>
    rw [List.forIn_cons,List.forIn_cons]
    rcases admissible with rfl | rfl
    · have remains : Opened src [] w next := by simpa [probes] using original
      by_cases hd : d[0]? = some 47
      · simpa [hd,List.filterM,List.filterAuxM,bind_assoc,probes,idBind,idPure] using (ih kept [] (.inl rfl) (by simpa [probes] using remains))
      · simpa [hd,List.filterM,List.filterAuxM,bind_assoc,probes,idBind,idPure] using (ih (kept.push d) [] (.inl rfl) (by simpa [probes] using remains))
    · by_cases hd : d[0]? = some 47
      · simp [probes,hd] at original
        cases original with
        | cons opened more =>
          cases hv : eligible (d.push 47 ++ dep) <;>
            simp only [hv] at opened more
          · simpa [hd,List.filterM,List.filterAuxM,bind_assoc,-bind_pure_comp,bindIO,pureIO,opened,hv,idBind,idPure] using
              (ih kept [dep] (.inr rfl) (by simpa using more))
          · simpa [hd,List.filterM,List.filterAuxM,bind_assoc,-bind_pure_comp,bindIO,pureIO,opened,hv,idBind,idPure] using
              (ih (kept.push d) [] (.inl rfl) (by simpa using more))
      · simpa [hd,bind_assoc,probes] using (ih (kept.push d) [dep] (.inr rfl) (by simpa [probes,hd] using original))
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
    mainBytes (["--shrink-rpath",name].map String.toUTF8) w = (do
      try writeOutput name output; return 0
      catch e => (← IO.getStderr).putStrLn s!"patchelf: {e}"; return 1 : IO UInt32) next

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
