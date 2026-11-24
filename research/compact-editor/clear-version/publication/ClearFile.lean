import OneInput
import Batteries.Tactic.OpenPrivate
open Editor CommandLaw
open private NameSet options argument change readInput from Main

/-- A fixed original symbol-version reading still reaches the normal in-place write.
    Its success, failure and effects occur in the world after the actual read. -/
theorem CommandLaw.clear_fixed (file name : String) (plain : file.startsWith "-" = false)
    (literal : name.startsWith "@" = false) (head : Header.check src = .ok ())
    (version : SymbolVersion.named src = .ok (ver,rs))
    (fixed : SymbolVersion.cleared rs [name.toUTF8] = rs)
    (read : IO.FS.readBinFile file w = .ok src wr) :
    main ["--clear-symbol-version",name,file] w = (do
      try writeOutput file src; return 0
      catch e => (← IO.getStderr).putStrLn s!"patchelf: {e}"; return 1 : IO UInt32) wr := by
  have pb {α β : Type} (a : α) (f : α → IO β) : (pure a >>= f) = f a := rfl
  have opts : options start ["--clear-symbol-version",name,file] = pure (some (fileCommand (some file) false none false (({} : NameSet).insert name.toUTF8))) := by
    unfold start fileCommand
    rw [options]
    simp only [argument,literal,Bool.false_eq_true,ite_false,pb]
    rw [options]
    · simp [options,Option.toArray,plain]
    all_goals intros; subst file; revert plain; decide +kernel
  obtain ⟨et,ty⟩ := typeWord head
  have empty : (({} : NameSet).insert name.toByteArray).isEmpty = false := rfl
  have cleared : SymbolVersion.clear src (({} : NameSet).insert name.toByteArray).toList = .ok src :=
    SymbolVersion.clear_unchanged version fixed
  have ac : change src (fileCommand (some file) false none false (({} : NameSet).insert name.toUTF8)) = pure src := by
    simp [change,fileCommand,head,ty,empty,cleared,IO.ofExcept,pb,ByteArray.isEmpty]
  simp only [start,fileCommand,Option.toArray] at opts ac
  simp only [main,List.isEmpty_cons,Bool.false_eq_true,ite_false,opts,← Array.forIn_toList,
    List.forIn_cons,List.forIn_nil,readInput,bindIO,catchIO,pureIO,read,ac]
  simp only [show (({} : NameSet).insert name.toUTF8).isEmpty = false from rfl,
    Bool.not_false,Bool.or_true,Bool.true_or,ite_true,Option.filter_none,Option.getD_none,bindIO,pureIO]
  cases writeOutput file src wr <;> rfl
