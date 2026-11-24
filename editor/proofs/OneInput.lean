import Main
import Batteries.Lean.LawfulMonad
import Batteries.Tactic.OpenPrivate
open Editor
open private CLIError CLI processWords Word.message runWords Word Word.text Word.bytes Word.ofBytes argument Word.read Word.write Word.startsDash NameSet Command Command.mk Command.inputs Command.output debugLine options change readInput from Main

abbrev CommandLaw.textOptions (c : Command) (args : List String) := options c (args.map Word.text)

def CommandLaw.fileCommand (file : Option String) (build : Bool) (page : Option Nat) (noDefault : Bool := false) (versions : NameSet := {}) (debug : Bool := false)
    (keepOld := false) (abi : Option String := none) (path : Option ByteArray := none) : Command :=
  Command.mk keepOld (file.map Word.text).toArray none none page debug false .empty false abi false none false none false false versions noDefault false build
    [] [] {} false false false path none []

abbrev CommandLaw.start := CommandLaw.fileCommand none false none

/-- The ordinary parser's final plain filename, independently of the chosen editing family. -/
theorem CommandLaw.lastFile (file : String) (plain : file.startsWith "-" = false)
    (build flag : Bool) (versions : NameSet) (keep : Bool) (abi : Option String) :
    CommandLaw.textOptions (fileCommand none build none flag versions false keep abi) [file] =
      pure (some (fileCommand (some file) build none flag versions false keep abi)) := by
  unfold fileCommand
  simp only [textOptions,List.map_cons,List.map_nil]
  rw [options]
  · simp [options,Option.toArray,Word.startsDash,plain]
  all_goals intros; cases (by assumption : Word.text file = _); revert plain; decide +kernel

theorem CommandLaw.pureIO {α : Type} (a : α) (w) : (pure a : IO α) w = .ok a w := rfl

namespace CommandLaw
/-- Text filenames keep the original IO error and its post-read world. -/
def textInput (file : String) : IO ByteArray := do
  try IO.FS.readBinFile file
  catch
    | .noFileOrDirectory .. => throw (IO.userError s!"getting info about '{file}': No such file or directory")
    | e => throw e

abbrev liftText (x : IO α) : CLI α := EIO.adapt Sum.inl x
theorem liftBind {α β : Type} (x : IO α) (f : α → IO β) :
    liftText (x >>= f) = (liftText x >>= fun a => liftText (f a)) := by
  funext w
  change EIO.adapt _ (EST.bind x f) w = EST.bind (EIO.adapt _ x) _ w
  simp only [EIO.adapt,EST.bind]
  cases x w <;> rfl
theorem liftMap {α β : Type} (x : IO α) (f : α → β) :
    liftText (f <$> x) = f <$> liftText x := by
  rw [← bind_pure_comp, ← bind_pure_comp,liftBind]; rfl
theorem liftBase (x : BaseIO α) : liftText (liftM x) = (liftM x : CLI α) := by
  funext w
  change EIO.adapt _ (BaseIO.toEIO x) w = BaseIO.toEIO x w
  simp only [EIO.adapt,BaseIO.toEIO]
theorem liftPure (x : α) : liftText (pure x) = pure x := rfl
theorem bindIO {ε α β : Type} (x : EIO ε α) (f : α → EIO ε β) (w) :
    (x >>= f) w = (match x w with | .ok a s => f a s | .error e s => .error e s) := by
  change EST.bind x f w = _; unfold EST.bind; cases x w <;> rfl
theorem catchIO {ε α : Type} (x : EIO ε α) (f : ε → EIO ε α) (w) :
    (tryCatch x f) w = (match x w with | .ok a s => .ok a s | .error e s => f e s) := by
  change EST.tryCatch x f w = _; unfold EST.tryCatch; cases x w <;> rfl
theorem baseLift {ε α : Type} (x : BaseIO α) (w) :
    (liftM x : EIO ε α) w = (match x w with | .mk a t => .ok a t) := rfl

theorem readText (file : String) : readInput (Word.text file) = liftText (textInput file) := by
  funext w
  simp only [readInput,Word.read,bindIO,baseLift,EIO.toBaseIO,liftText,EIO.adapt,textInput,catchIO]
  cases IO.FS.readBinFile file w with
  | ok => rfl
  | error e s => cases e <;> rfl
end CommandLaw

macro "fileResult" : tactic => `(tactic|
  (try simp only [← bind_pure_comp, CommandLaw.bindIO, CommandLaw.baseLift]
   repeat' first | rfl | split <;> simp_all only [← bind_pure_comp, CommandLaw.bindIO, CommandLaw.baseLift]))

namespace CommandLaw
def readFileMode (file : String) : IO (Bool × ByteArray) := do
  let debug := (← IO.getEnv "PATCHELF_DEBUG").isSome
  if debug then debugLine (s!"patching ELF file '{file}'").toUTF8
  return (debug, ← textInput file)

theorem readFileMode_quiet {file : String} (quiet : (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env)
    (read : IO.FS.readBinFile file env = .ok src wr) : readFileMode file w = .ok (false,src) wr := by
  simp [readFileMode,-bind_pure_comp,bindIO,pureIO,quiet,textInput,catchIO,read]

def fileAction (file : String) (build flag : Bool) (pg : Option Nat) (versions : NameSet)
    (keepOld : Bool) (abi : Option String) (path : Option ByteArray) : IO UInt32 := do
    let (d,b) ← readFileMode file
    let out ← change b (fileCommand (some file) build pg flag versions d keepOld abi path)
    if !versions.isEmpty || out != b then
      if d then
        if versions.isEmpty && out == b then debugLine "not modified, but alwaysWrite=true".toUTF8
        debugLine (s!"writing {file}").toUTF8
      writeOutput file out
    return 0

def fileErrors (act : IO UInt32) : IO UInt32 := tryCatch act fun e => do
  (← IO.getStderr).putStrLn s!"patchelf: {e}"
  return 1

/-- Exact one-file action for the ordinary parser result, including both output modes. -/
theorem singleCommand (args : List String) (nonempty : args.isEmpty = false) (file : String)
    (build flag : Bool) (pg : Option Nat) (versions : NameSet) (keepOld : Bool) (abi : Option String) (path : Option ByteArray)
    (opts : CommandLaw.textOptions start args = pure (some (fileCommand (some file) build pg flag versions false keepOld abi path))) :
    main args = fileErrors (fileAction file build flag pg versions keepOld abi path) := by
  let action := fileAction file build flag pg versions keepOld abi path
  have processed : processWords (args.map Word.text) = liftText action := by
    simp only [start,fileCommand,textOptions,Option.toArray,Option.map_some,Option.map_none] at opts
    simp [processWords,nonempty,opts,action,fileAction,readFileMode,Word.write,Word.bytes,fileCommand,
      ← Array.forIn_toList,List.forIn_cons,bind_assoc,liftBind,liftBase,readText]
    iterate 3 congr 1
    funext level
    cases level <;> simp [← bind_pure_comp,liftBind,liftBase,liftPure]
    all_goals repeat' (congr 1; funext x)
    all_goals first | rfl | split <;> simp_all [liftMap,liftPure]
    all_goals first | rfl | split <;> simp_all [liftBind,liftMap,liftBase]
    all_goals rfl
  change runWords _ = fileErrors action
  simp only [runWords,processed,fileErrors]
  funext w
  simp only [bindIO,catchIO,baseLift,EIO.toBaseIO,liftText,EIO.adapt]
  cases action w <;> simp only [bindIO,baseLift] <;> rfl
abbrev singleMode (args : List String) (nonempty : args.isEmpty = false) (file : String)
    (build flag : Bool) (pg : Option Nat) (versions : NameSet) :=
  singleCommand args nonempty file build flag pg versions false none none
end CommandLaw

/-- The CLI word representation preserves all byte arrays, including ill-formed UTF-8. -/
theorem CommandLaw.bytes_ofBytes (b : ByteArray) : (Word.ofBytes b).bytes = b := by
  unfold Word.ofBytes String.fromUTF8?
  split <;> rfl

private theorem first_at (s : String) (yes : s.startsWith "@") : s.toUTF8[0]? = some 64 := by
  obtain ⟨t,ht⟩ := String.startsWith_string_iff.mp yes
  have eq : "@" ++ String.ofList t = s := String.toList_inj.mp (by simpa using ht)
  subst s
  change ("@".toByteArray ++ (String.ofList t).toByteArray).data[0]? = some 64
  rw [ByteArray.data_append, Array.getElem?_append_left (by decide)]; rfl

theorem CommandLaw.argument_literal (b : ByteArray) (literal : b[0]? ≠ some 64) :
    argument (Word.ofBytes b) = pure b := by
  unfold Word.ofBytes String.fromUTF8?
  split
  · rename_i valid
    exact ite_eq_right (fun h => literal (first_at (String.fromUTF8 b valid) h))
  · simp [argument, literal]
