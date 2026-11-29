import Main
import Batteries.Lean.LawfulMonad
import Batteries.Tactic.OpenPrivate
open Editor
open private CLI processWords writeFileResult Word.fail runWords Word Word.text Word.bytes Word.ofBytes argument Word.write Word.write.eq_1 NameSet Command Command.inputs Command.output Command.debug Command.printSoname Command.printPath Command.printInterpreter Command.printNeeded debugLine options fileEdit readInput from Main

abbrev CommandLaw.textOptions (c : Command) (args : List String) := options c (args.map Word.text)

/-- Named updates for proof clients of the private CLI record, inheriting the parser defaults. -/
structure CommandLaw.CommandView extends Command

def CommandLaw.fileCommand (file : Option String) (build : Bool) (page : Option Nat) (noDefault : Bool := false) (versions : NameSet := {}) (debug : Bool := false)
    (keepOld := false) (abi : Option String := none) (path : Option ByteArray := none) (replacements : List (ByteArray × ByteArray) := [])
    (force := false) (addition : Option ByteArray := none) (print := false) (shrinking := false) (removing := false) : Command :=
  ({ inputs := (file.map Word.text).toArray, buildCache := build, pageSize := page, noDefaultLib := noDefault,
     clearVersions := versions, debug, keepOld, abi, setPath := path, replacements, forceRpath := force,
     addPath := addition, printPath := print, shrink := shrinking, removePath := removing } : CommandView).toCommand

abbrev CommandLaw.start := CommandLaw.fileCommand none false none

abbrev CommandLaw.appendInput (w : Word) : Command → Command := fun c =>
  { CommandView.mk c with inputs := (Command.inputs c).push w }.toCommand

theorem CommandLaw.plainInput (c : Command) (file : String) (plain : file.startsWith "-" = false) (rest : List Word) :
    options c (Word.text file :: rest) = options (appendInput (Word.text file) c) rest := by
  cases c
  rw [options]
  all_goals intros; cases (by assumption : Word.text file = _); revert plain; decide +kernel

open Lean.Parser.Tactic in
macro "parseFileOptions " plain:ident " [" extra:simpLemma,* "]" : tactic => `(tactic|
  simp [CommandLaw.textOptions,CommandLaw.start,CommandLaw.fileCommand,options,
    CommandLaw.plainInput _ _ $plain,CommandLaw.appendInput,argument,Word.bytes,Option.toArray,$extra,*])

/-- The ordinary parser's final plain filename, independently of the chosen editing family. -/
theorem CommandLaw.lastFile (file : String) (plain : file.startsWith "-" = false)
    (build flag : Bool) (versions : NameSet) (keep : Bool) (abi : Option String) :
    CommandLaw.textOptions (fileCommand none build none flag versions false keep abi) [file] =
      pure (some (fileCommand (some file) build none flag versions false keep abi)) := by
  unfold textOptions
  rw [List.map_cons,plainInput _ file plain]
  simp [options,fileCommand,appendInput,Option.toArray]

theorem CommandLaw.pureIO {α : Type} (a : α) (w) : (pure a : IO α) w = .ok a w := rfl

namespace CommandLaw
theorem bindIO {ε α β : Type} (x : EIO ε α) (f : α → EIO ε β) (w) :
    (x >>= f) w = (match x w with | .ok a s => f a s | .error e s => .error e s) := by
  change EST.bind x f w = _; unfold EST.bind; cases x w <;> rfl
theorem catchIO {ε α : Type} (x : EIO ε α) (f : ε → EIO ε α) (w) :
    (tryCatch x f) w = (match x w with | .ok a s => .ok a s | .error e s => f e s) := by
  change EST.tryCatch x f w = _; unfold EST.tryCatch; cases x w <;> rfl
theorem baseLift {ε α : Type} (x : BaseIO α) (w) :
    (liftM x : EIO ε α) w = (match x w with | .mk a t => .ok a t) := rfl

end CommandLaw

macro "fileResult" : tactic => `(tactic|
  (try simp only [← bind_pure_comp, CommandLaw.bindIO, CommandLaw.baseLift]
   repeat' first | rfl | split <;> simp_all only [← bind_pure_comp, CommandLaw.bindIO, CommandLaw.baseLift]))

namespace CommandLaw
private def readMode (file : String) (announce : Bool) : IO (Bool × ByteArray) := do
  let debug := (← IO.getEnv "PATCHELF_DEBUG").isSome
  if debug && announce then debugLine (s!"patching ELF file '{file}'").toUTF8
  return (debug, ← Editor.SearchPath.readFile file)

def readFileMode (file : String) := readMode file true

theorem readFileMode_quiet {file : String} (quiet : (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env)
    (read : Editor.SearchPath.readFile file env = .ok src wr) : readFileMode file w = .ok (false,src) wr := by
  simp [readFileMode,readMode,-bind_pure_comp,bindIO,pureIO,quiet,read]

@[simp] def storeEdit (file : String) (debug : Bool) (remaining : IO (Option ByteArray)) : IO UInt32 := do
  writeFileResult (Word.text file) none debug .empty (← remaining)
  return 0

@[simp] def withEdit (file : String) (edit : Bool → ByteArray → IO (Option ByteArray)) : IO UInt32 := do
  let (debug,src) ← readFileMode file
  storeEdit file debug (edit debug src)

def fileAction (file : String) (build flag : Bool) (pg : Option Nat) (versions : NameSet)
    (keepOld : Bool) (abi : Option String) (path : Option ByteArray) (replacements : List (ByteArray × ByteArray) := []) (force := false) (shrinking := false) (addition : Option ByteArray := none) (removing := false) : IO UInt32 :=
  withEdit file fun d b => fileEdit b (fileCommand (some file) build pg flag versions d keepOld abi path replacements (force := force) (addition := addition) (shrinking := shrinking) (removing := removing))

def fileErrors (act : IO UInt32) : IO UInt32 := tryCatch act fun e => do
  (← IO.getStderr).putStrLn s!"patchelf: {e}"
  return 1

/-- The public writer and its ordinary diagnostic, at the world where editing finished. -/
abbrev writeResult (file : String) (out : ByteArray) : IO UInt32 := do
  try writeOutput file out; return 0
  catch e => (← IO.getStderr).putStrLn s!"patchelf: {e}"; return 1

theorem writeResult_of {file : String} {action : IO UInt32}
    (same : action w = (do writeOutput file out; return 0 : IO UInt32) next) :
    fileErrors action w = writeResult file out next := by
  simp only [writeResult,fileErrors,catchIO,same,bindIO]
  cases writeOutput file out next <;> fileResult

abbrev writeMode (file : String) (out : ByteArray) :=
  fileErrors (withEdit file fun _ _ => pure (some out))

/-- Reading selects both the actual bytes and diagnostic mode before the common write. -/
theorem withWrite (file : String) (edit : Bool → ByteArray → IO (Option ByteArray))
    (read : ∀ d b t, readFileMode file w = .ok (d,b) t → b = src)
    (act : ∀ d, edit d src = pure (some out)) :
    fileErrors (withEdit file edit) w = writeMode file out w := by
  simp only [writeMode,fileErrors,withEdit,catchIO,bindIO]
  cases h : readFileMode file w with
  | error => rfl
  | ok pair t =>
    obtain ⟨d,b⟩ := pair
    cases read d b t h; simp [act]

/-- The same residual action also covers errors and debugging after an observed read. -/
def publication (file : String) (remaining : IO (Option ByteArray)) : IO UInt32 :=
  fileErrors (storeEdit file false remaining)

theorem atRead (edit : Bool → ByteArray → IO (Option ByteArray))
    (read : readFileMode file w = .ok (debug,src) t) :
    fileErrors (withEdit file edit) w = fileErrors (storeEdit file debug (edit debug src)) t := by
  simp only [withEdit,fileErrors,catchIO,bindIO,read]

theorem publishWrite (remaining : IO (Option ByteArray))
    (step : remaining w = .ok (some out) t) : publication file remaining w = writeResult file out t := by
  apply writeResult_of
  simp [-bind_pure_comp,bindIO,step,pureIO,Word.write]

private def debugging (c : Command) (debug : Bool) : Command :=
  { CommandView.mk c with debug }.toCommand

private def oneAction (file : String) (c : Command) : IO UInt32 := do
  let (debug,src) ← readMode file (!(Command.printInterpreter c || Command.printPath c || Command.printSoname c || Command.printNeeded c))
  writeFileResult (Word.text file) (Command.output c) debug src (← fileEdit src (debugging c debug))
  return 0

private theorem one (args : List String) (nonempty : args.isEmpty = false) (file : String) (c : Command)
    (opts : textOptions start args = pure (some c)) (inputs : Command.inputs c = #[Word.text file])
    (debug : Command.debug c = false) :
    main args = fileErrors (oneAction file c) := by
  have processed : processWords (args.map Word.text) = (liftM (oneAction file c) : CLI _) := by
    simp only [start,fileCommand,textOptions,Option.toArray,Option.map_none] at opts
    cases c
    dsimp only at inputs debug
    cases inputs; cases debug
    simp [processWords,nonempty,opts,oneAction,readMode,debugging,Word.bytes,-writeFileResult,
      ← Array.forIn_toList,List.forIn_cons,bind_assoc,readInput]
    iterate 3 congr 1
    funext level
    cases level <;> simp [← bind_pure_comp]
    all_goals try split <;> simp_all
    all_goals repeat' (congr 1; funext x)
    all_goals first | rfl | rename_i out; cases out <;> simp <;> rfl
  change runWords _ = fileErrors _
  simp only [runWords,processed,fileErrors]
  funext w
  simp only [bindIO,catchIO,baseLift,EIO.toBaseIO,ExceptT.run_liftM,← bind_pure_comp]
  cases oneAction file c w <;> simp only [bindIO,baseLift] <;> rfl

theorem singleCommand (args : List String) (nonempty : args.isEmpty = false) (file : String)
    (build flag : Bool) (pg : Option Nat) (versions : NameSet) (keepOld : Bool) (abi : Option String) (path : Option ByteArray)
    {replacements : List (ByteArray × ByteArray)} {addition : Option ByteArray} {force shrinking removing : Bool}
    (opts : CommandLaw.textOptions start args = pure (some (fileCommand (some file) build pg flag versions false keepOld abi path replacements (force := force) (addition := addition) (shrinking := shrinking) (removing := removing)))) :
    main args = fileErrors (fileAction file build flag pg versions keepOld abi path replacements force shrinking addition removing) := by
  rw [one _ nonempty file _ opts rfl rfl]
  rfl

theorem singleQuiet (args : List String) (nonempty : args.isEmpty = false) (file : String) (c : Command)
    (opts : textOptions start args = pure (some c)) (inputs : Command.inputs c = #[Word.text file])
    (debug : Command.debug c = false) (output : Command.output c = none)
    (quiet : (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env)
    (read : Editor.SearchPath.readFile file env = .ok src wr) :
    mainBytes (args.map String.toUTF8) w = publication file (fileEdit src c) wr := by
  rw [mainBytes_text,one _ nonempty file _ opts inputs debug]
  cases c
  dsimp only at debug output
  cases debug; cases output
  simp [fileErrors,oneAction,debugging,publication,readMode,catchIO,bindIO,pureIO,-bind_pure_comp,quiet,read]
abbrev singleMode (args : List String) (nonempty : args.isEmpty = false) (file : String)
    (build flag : Bool) (pg : Option Nat) (versions : NameSet) :=
  singleCommand (removing := false) (shrinking := false) (force := false) (addition := none) (replacements := []) args nonempty file build flag pg versions false none none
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

/-- The selected representation reports either IO failures or raw diagnostic bytes. -/
def CommandLaw.joined (x : ExceptT ByteArray IO α) : EIO (Sum IO.Error ByteArray) α := fun w =>
  match x.run w with
  | .error e t => .error (.inl e) t
  | .ok (.error b) t => .error (.inr b) t
  | .ok (.ok a) t => .ok a t

/-- Recover exactly the earlier error type, successful byte value and final world. -/
theorem CommandLaw.literal_joined (b : ByteArray) (h : b[0]? ≠ some 64) :
    joined (argument (Word.ofBytes b)) = (pure b : EIO (Sum IO.Error ByteArray) _) := by
  rw [argument_literal b h]; rfl

attribute [simp] Word.write.eq_1
