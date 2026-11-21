import Old_flagFile
namespace Patchelf.CLI
open Patchelf.Elf
def previousRun (args : List String) (process : Bool := false) : IO UInt32 := do
  try
    if args.isEmpty then IO.eprint flagHelp; return (1 : UInt32)
    match ← parseFlagArgs args {} process with
    | .help => IO.eprint (flagHelp ++ "\nFor subcommand usage, run `patchelf help`.\n")
    | .version => IO.println flagVersion
    | .files a =>
      let debug := a.has "--debug" || (← IO.getEnv "PATCHELF_DEBUG").isSome
      Patchelf.Log.setEnabled debug
      let opts : Options := {
        debug
        pageSize := (a.value "--page-size").bind String.toNat?
        outputPath := ((a.value "--output").filter (· != "")).map System.FilePath.mk
        forceRpath := a.has "--force-rpath" }
      for path in a.files do
        Patchelf.Log.debug s!"processing {path}"
        prior_flagFile a opts path
    return (0 : UInt32)
  catch e =>
    IO.eprintln s!"patchelf: {e}"
    return (1 : UInt32)


theorem literal : @runFlags = @previousRun := by
  unfold runFlags previousRun
  rw [flagFile_same]
  rfl
#print axioms literal
end Patchelf.CLI
