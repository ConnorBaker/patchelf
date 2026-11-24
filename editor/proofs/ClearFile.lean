import OneInput
import Batteries.Tactic.OpenPrivate
import Batteries.Lean.LawfulMonad
open Editor CommandLaw
open private NameSet Command options argument fileEdit readInput debugLine from Main
namespace CommandLaw

private theorem clearArgs (file name : String) (plain : file.startsWith "-" = false) (literal : name.startsWith "@" = false) : CommandLaw.textOptions start ["--clear-symbol-version",name,file] = pure (some (fileCommand (some file) false none false (({} : NameSet).insert name.toUTF8))) := by
  unfold start
  simp only [CommandLaw.textOptions,List.map_cons,List.map_nil]
  rw [options]
  simp only [argument,literal,Bool.false_eq_true,ite_false,pure_bind]
  exact lastFile file plain false false _ false none

/-- From every successful invocation read, the fixed clearing request writes the original
    bytes. Includes the environment lookup, both diagnostics, and the actual error continuation. -/
theorem clear_fixed_mode (file name : String) (plain : file.startsWith "-" = false)
    (literal : name.startsWith "@" = false) (head : Header.check src = .ok ())
    (version : SymbolVersion.named src = .ok (ver,rs)) (fixed : SymbolVersion.cleared rs [name.toUTF8] = rs)
    (read : ∀ debug b t, readFileMode file w = .ok (debug,b) t → b = src) :
    main ["--clear-symbol-version",name,file] w = (do
      try
        let (debug,_) ← readFileMode file
        if debug then debugLine (s!"writing {file}").toUTF8
        writeOutput file src
        return 0
      catch e => (← IO.getStderr).putStrLn s!"patchelf: {e}"; return 1 : IO UInt32) w := by
  have empty : (({} : NameSet).insert name.toByteArray).isEmpty = false := rfl
  have cleared : SymbolVersion.clear src (({} : NameSet).insert name.toByteArray).toList = .ok src :=
    SymbolVersion.clear_unchanged version fixed
  have ac (d : Bool) : fileEdit src (fileCommand (some file) false none false (({} : NameSet).insert name.toUTF8) d) = pure (some src) := by
    cases d <;> simp [fileEdit,fileCommand,head,empty,cleared,IO.ofExcept,ByteArray.isEmpty]
  rw [singleMode _ rfl file false false none _ (clearArgs file name plain literal)]
  simp only [fileErrors,fileAction,catchIO,bindIO]
  cases h : readFileMode file w with
  | error => simp only; fileResult
  | ok pair t =>
    obtain ⟨d,b⟩ := pair
    have := read d b t h
    subst b
    simp only [ac,pureIO]
    simp
    cases d <;> simp only [Bool.false_eq_true, ite_true, ite_false, ← bind_pure_comp,bindIO,baseLift]
    · cases writeOutput file src t <;> fileResult
    · cases writeOutput file src (debugLine ((toString "writing ").toByteArray ++ (toString file).toByteArray) t).state <;> fileResult
/-- A fixed original symbol-version reading still reaches the normal in-place write.
    Its success, failure and effects occur in the world after the actual read. -/
theorem clear_fixed (file name : String) (plain : file.startsWith "-" = false)
    (literal : name.startsWith "@" = false) (head : Header.check src = .ok ())
    (version : SymbolVersion.named src = .ok (ver,rs))
    (fixed : SymbolVersion.cleared rs [name.toUTF8] = rs)
    (quiet : (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env) (read : IO.FS.readBinFile file env = .ok src wr) :
    main ["--clear-symbol-version",name,file] w = (do
      try writeOutput file src; return 0
      catch e => (← IO.getStderr).putStrLn s!"patchelf: {e}"; return 1 : IO UInt32) wr := by
  have opened := readFileMode_quiet quiet read
  rw [clear_fixed_mode file name plain literal head version fixed (by
    intro d b t h; rw [opened] at h; cases h; rfl)]
  simp only [catchIO,bindIO,opened,Bool.false_eq_true,ite_false]
end CommandLaw
