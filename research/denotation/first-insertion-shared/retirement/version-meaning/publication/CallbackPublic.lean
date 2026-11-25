import FirstPath
import FileReading
import Prior
import CallbackSource

open Editor Dynamic CommandLaw FileReading
open private lookupAbsent from FirstPath
open private Command Word Word.text Word.bytes options fileEdit withHeader argument afterInterpreterPrint line from Main
open private one oneAction readMode from OneInput

namespace CallbackPublic

def args (file path : String) (print after : Bool := false) :=
  let report := if print then ["--print-rpath"] else []
  let edit := ["--set-rpath",path]
  (if after then edit ++ report else report ++ edit) ++ [file]

private def command (file : String) (path : ByteArray) (print : Bool) :=
  fileCommand (some file) false none (path := some path) (print := print)

private theorem parsed (file path : String) (print after : Bool)
    (plain : file.startsWith "-" = false) (literal : path.startsWith "@" = false) :
    textOptions start (args file path print after) = pure (some (command file path.toUTF8 print)) := by
  cases print <;> cases after <;> parseFileOptions plain [args,command,literal]

/-- A failed read is diagnosed in its subsequent IO world before any report or write. -/
theorem readFailure (file path : String) (print after : Bool) (plain : file.startsWith "-" = false)
    (literal : path.startsWith "@" = false) (quiet : (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env)
    (failed : SearchPath.readFile file env = .error e wr) :
    mainBytes ((args file path print after).map String.toUTF8) w = fileErrors (throw e) wr := by
  rw [mainBytes_text,one _ (by cases print <;> cases after <;> rfl) file _ (parsed file path print after plain literal) rfl rfl rfl]
  simp [-bind_pure_comp,oneAction,readMode,fileErrors,catchIO,bindIO,quiet,failed,pureIO]
  rfl

def report (print : Bool) : IO Unit := if print then line .empty else pure ()

private def paths (ns : Names) (tag : Nat) :=
  ns.filterMap fun row => if row.1 == tag then some row.2 else none

private structure Input (src path : ByteArray) where
  ns : Names
  head : Header.check src = .ok ()
  cache : cacheMarker src = false
  nonempty : path.isEmpty = false
  roots : pathNames? src true = .ok (some ns)
  legacy : paths ns 15 = []
  modern : paths ns 29 = []
  blank : printPath? src = .ok (some .empty)

private def initial (src path : ByteArray) : Option (Input src path) := do
  let ⟨head,cache,nonempty,blank⟩ ← verified ((Header.check src).toOption = some () ∧
    cacheMarker src = false ∧ path.isEmpty = false ∧ (printPath? src).toOption = some (some .empty))
  let ⟨some ns,roots⟩ ← (witness (pathNames? src true)).toOption | none
  let ⟨legacy,modern⟩ ← verified (paths ns 15 = [] ∧ paths ns 29 = [])
  return ⟨ns,okOfSome head,cache,nonempty,roots,legacy,modern,okOfSome blank⟩

private def finish (src path : ByteArray) (result : Except String ByteArray) : IO (Option ByteArray) := do
  let out ← IO.ofExcept result
  unless (← IO.ofExcept (printPath? out)) == some path do throw (IO.userError "emitted named path differs")
  return if out != src then some out else none

private theorem action (src path : ByteArray) (file : String) (print : Bool) (start : Input src path)
    (prior : insertName src 29 path none = .error why) :
    fileEdit src (command file path print) =
      (do report print; finish src path (FirstRunpath.realize src path <|> .error why)) := by
  obtain ⟨ns,head,cache,nonempty,roots,legacy,modern,blank⟩ := start
  have absent15 := lookupAbsent ns 15 legacy
  have absent29 := lookupAbsent ns 29 modern
  dsimp only [paths] at legacy modern
  simp only [beq_iff_eq] at legacy modern
  cases print <;> simp [fileEdit,withHeader,afterInterpreterPrint,command,fileCommand,head,cache,nonempty,roots,
    absent15,absent29,legacy,modern,ResolutionCache.edit,IO.ofExcept,prior,blank,report,finish,
    show ByteArray.empty.isEmpty = true from rfl]

private abbrev Delivers (src : ByteArray) (file path : String) (step : Bool → IO (Option ByteArray)) :=
  ∀ print after w env wr, file.startsWith "-" = false → path.startsWith "@" = false →
    (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env → SearchPath.readFile file env = .ok src wr →
    mainBytes ((args file path print after).map String.toUTF8) w = publication file (step print) wr

private theorem selected (file path : String) (start : Input src path.toUTF8)
    (prior : insertName src 29 path.toUTF8 none = .error why) :
    Delivers src file path (fun print => do report print; finish src path.toUTF8 (FirstRunpath.realize src path.toUTF8 <|> .error why)) := by
  intro print after w env wr plain literal quiet read
  rw [singleQuiet _ (by cases print <;> cases after <;> rfl) file _ (parsed file path print after plain literal) rfl rfl rfl quiet read,
    action src path.toUTF8 file print start prior]

structure Publication (src : ByteArray) (file path : String) (symbol : ByteArray) where
  offer : CallbackSource.Offer src path.toUTF8 symbol
  fileLaw : Delivers src file path (fun print => (fun _ => some offer.out) <$> report print)

/-- Realize the fallback from the source offer and elect the public SET branch on the same file. -/
def qualify (src : ByteArray) (file path : String) (symbol := "exported_api".toUTF8) :
    Option (Publication src file path symbol) := do
  let name := path.toUTF8
  let offer ← CallbackSource.fromOriginal src name symbol
  let start ← initial src name
  have diff : offer.out ≠ src := by
    intro same
    have eq := start.blank.symm.trans (same ▸ offer.pathRead)
    have n : name = .empty := (Option.some.inj (Except.ok.inj eq)).symm
    have nonempty := start.nonempty
    rw [n] at nonempty
    contradiction
  let ⟨earlier⟩ ← Prior.fromOriginal src name
  return ⟨offer,by
    obtain ⟨why,prior⟩ := earlier
    have chosen : (FirstRunpath.realize src name <|> Except.error why) = .ok offer.out := by rw [offer.inner]; rfl
    intro print after w env wr plain literal quiet read
    rw [selected file path start prior print after w env wr plain literal quiet read,chosen]
    congr 1
    rw [show finish src name (.ok offer.out) = pure (some offer.out) from by simp [finish,IO.ofExcept,offer.pathRead,diff]]
    simp⟩

/-- If the original geometry rejects the callback too, Main reports the preceding writer's error. -/
def refusal (src : ByteArray) (file path : String) : Option (PLift (∃ why,
    insertName src 29 path.toUTF8 none = .error why ∧
    Delivers src file path (fun print => do report print; throw (IO.userError why)))) := do
  let start ← initial src path.toUTF8
  let ⟨earlier⟩ ← Prior.fromOriginal src path.toUTF8
  match failed : CallbackSource.acquire src path.toUTF8 with
  | .ok _ => none
  | .error _ => return ⟨by
      obtain ⟨why,prior⟩ := earlier
      refine ⟨why,prior,?_⟩
      have selectedError : (FirstRunpath.realize src path.toUTF8 <|> Except.error why) = .error why := by
        rw [CallbackSource.factor,failed]; rfl
      intro print after w env wr plain literal quiet read
      rw [selected file path start prior print after w env wr plain literal quiet read,selectedError]
      rfl⟩

end CallbackPublic
