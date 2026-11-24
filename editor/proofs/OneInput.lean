import Main
import Batteries.Lean.LawfulMonad
import Batteries.Tactic.OpenPrivate
open Editor
open private NameSet Command Command.mk Command.inputs Command.output debugLine options change readInput from Main

def CommandLaw.fileCommand (file : Option String) (build : Bool) (page : Option Nat) (noDefault : Bool := false) (versions : NameSet := {}) (debug : Bool := false)
    (keepOld := false) (abi : Option String := none) (path : Option ByteArray := none) : Command :=
  Command.mk keepOld file.toArray none none page debug false .empty false abi false none false none false false versions noDefault false build
    [] [] {} false false false path none []

abbrev CommandLaw.start := CommandLaw.fileCommand none false none

/-- The ordinary parser's final plain filename, independently of the chosen editing family. -/
theorem CommandLaw.lastFile (file : String) (plain : file.startsWith "-" = false)
    (build flag : Bool) (versions : NameSet) (keep : Bool) (abi : Option String) :
    options (fileCommand none build none flag versions false keep abi) [file] =
      pure (some (fileCommand (some file) build none flag versions false keep abi)) := by
  unfold fileCommand
  rw [options]
  · simp [options,Option.toArray,plain]
  all_goals intros; subst file; revert plain; decide +kernel

theorem CommandLaw.bindIO {α β : Type} (x : IO α) (f : α → IO β) (w) :
    (x >>= f) w = (match x w with | .ok a s => f a s | .error e s => .error e s) := by
  change EST.bind x f w = _; unfold EST.bind; cases x w <;> rfl
theorem CommandLaw.catchIO {α : Type} (x : IO α) (f : IO.Error → IO α) (w) :
    (tryCatch x f) w = (match x w with | .ok a s => .ok a s | .error e s => f e s) := by
  change EST.tryCatch x f w = _; unfold EST.tryCatch; cases x w <;> rfl
theorem CommandLaw.pureIO {α : Type} (a : α) (w) : (pure a : IO α) w = .ok a w := rfl

namespace CommandLaw
def readFileMode (file : String) : IO (Bool × ByteArray) := do
  let debug := (← IO.getEnv "PATCHELF_DEBUG").isSome
  if debug then debugLine (s!"patching ELF file '{file}'").toUTF8
  return (debug, ← readInput file)

theorem readFileMode_quiet {file : String} (quiet : (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env)
    (read : IO.FS.readBinFile file env = .ok src wr) : readFileMode file w = .ok (false,src) wr := by
  simp [readFileMode,-bind_pure_comp,bindIO,pureIO,quiet,readInput,catchIO,read]

/-- Exact one-file action for the ordinary parser result, including both output modes. -/
theorem singleCommand (args : List String) (nonempty : args.isEmpty = false) (file : String)
    (build flag : Bool) (pg : Option Nat) (versions : NameSet) (keepOld : Bool) (abi : Option String) (path : Option ByteArray)
    (opts : options start args = pure (some (fileCommand (some file) build pg flag versions false keepOld abi path))) :
    main args = (do
      try
        let (d,b) ← readFileMode file
        let out ← change b (fileCommand (some file) build pg flag versions d keepOld abi path)
        if !versions.isEmpty || out != b then
          if d then
            if versions.isEmpty && out == b then debugLine "not modified, but alwaysWrite=true".toUTF8
            debugLine (s!"writing {file}").toUTF8
          writeOutput file out
        return 0
      catch e => (← IO.getStderr).putStrLn s!"patchelf: {e}"; return 1) := by
  simp only [start,fileCommand,Option.toArray] at opts
  simp [main,nonempty,opts,readFileMode,fileCommand,← Array.forIn_toList,List.forIn_cons,bind_assoc]
  iterate 3 congr 1
  funext level
  cases level <;> simp [← bind_pure_comp]
  all_goals repeat' (congr 1; funext x)
  all_goals split <;> simp_all
  all_goals split <;> simp_all
abbrev singleMode (args : List String) (nonempty : args.isEmpty = false) (file : String)
    (build flag : Bool) (pg : Option Nat) (versions : NameSet) :=
  singleCommand args nonempty file build flag pg versions false none none
end CommandLaw
