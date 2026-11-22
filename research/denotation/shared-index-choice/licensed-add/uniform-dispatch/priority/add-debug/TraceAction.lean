import Patchelf.CLI.Flags
open Patchelf Patchelf.CLI

namespace AddTrace

def editArgs (a : FlagArgs) : FlagArgs :=
  if (a.pathValue "--add-rpath").isSome then
    { a with flags := a.flags.filter (· != "--debug") } else a

def options (a : FlagArgs) (debug : Bool) : Options :=
  { debug := debug && !(a.pathValue "--add-rpath").isSome
    pageSize := (a.value "--page-size").bind String.toNat?
    outputPath := ((a.value "--output").filter (· != "")).map System.FilePath.mk
    forceRpath := a.has "--force-rpath" }

def file (a : FlagArgs) (debug : Bool) (p : System.FilePath) (watched : List Elf.ClassView.Span) :=
  flagFile (editArgs a) (options a debug) p watched

/-- The compiled command reaches this file action through its ordinary option parser. -/
theorem publicRun (argv : List String) (process : Bool) (watched : List Elf.ClassView.Span) :
    runFlags argv process watched = (do
      try
        if argv.isEmpty then IO.eprint flagHelp; return (1 : UInt32)
        match ← parseFlagArgs argv {} process with
        | .help => IO.eprint (flagHelp ++ "\nFor subcommand usage, run `patchelf help`.\n")
        | .version => IO.println flagVersion
        | .files a =>
          let debug := a.has "--debug" || (← IO.getEnv "PATCHELF_DEBUG").isSome
          Log.setEnabled debug
          for path in (editArgs a).files do
            Log.debug s!"processing {path}"
            file a debug path watched
        return (0 : UInt32)
      catch e =>
        IO.eprintln s!"patchelf: {e}"
        return (1 : UInt32)) := rfl

/-- Inserting a trace flag anywhere among other parsed flags preserves each complete
    file action when each invocation has the same enabled trace setting. -/
theorem insertTrace (a : FlagArgs) (xs ys : List String) (p : System.FilePath) (watched : List Elf.ClassView.Span)
    (add : (a.pathValue "--add-rpath").isSome = true) :
    file {a with flags := xs ++ "--debug" :: ys} true p watched =
      file {a with flags := xs ++ ys} true p watched := by
  have eqargs : editArgs {a with flags := xs ++ "--debug" :: ys} =
      editArgs {a with flags := xs ++ ys} := by
    simp [editArgs, FlagArgs.pathValue] at add ⊢
    simp_all
  have force : ({a with flags := xs ++ "--debug" :: ys} : FlagArgs).has "--force-rpath" =
      ({a with flags := xs ++ ys} : FlagArgs).has "--force-rpath" := by
    simp [FlagArgs.has]
  simp only [file,options,eqargs,force,FlagArgs.value,FlagArgs.pathValue]

theorem paths (a : FlagArgs) : (editArgs a).files = a.files := by
  unfold editArgs
  split <;> rfl

/-- Bare ADD certificates with the default file options apply under either trace setting. -/
theorem bareFile (a : FlagArgs) (p : System.FilePath) (watched : List Elf.ClassView.Span)
    (add : (a.pathValue "--add-rpath").isSome = true) (onlyTrace : a.flags.all (· == "--debug") = true)
    (debug : Bool) : file a debug p watched =
      flagFile {a with flags:=[]} (options a false) p watched := by
  have filtered : a.flags.filter (· != "--debug") = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro item member
    have h := List.all_eq_true.mp onlyTrace item member
    simp_all
  simp [file, editArgs, options, add, filtered]

end AddTrace
