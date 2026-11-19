import Patchelf.CLI.Flags

namespace Patchelf.Research.OutputAction
open CLI

/-- The exact filesystem actions selected by an explicit output operand. -/
def writeOutput (dest : System.FilePath) (bytes : ByteArray) : IO Unit := do
  let newFile := !(← dest.pathExists)
  IO.FS.writeBinFile dest bytes
  if newFile && !System.Platform.isWindows then
    let result ← IO.Process.output { cmd := "chmod", args := #["+x", "--", dest.toString] }
    if result.exitCode != 0 then throw <| IO.userError result.stderr

theorem publish_explicit (a : FlagArgs) (opts : Options) (inputPath : System.FilePath)
    (input out : ByteArray) {dest : String} (chosen : a.value "--output" = some dest)
    (target : opts.outputPath = some ⟨dest⟩) :
    publishFlagFile a opts inputPath input out = writeOutput ⟨dest⟩ out := by
  simp [publishFlagFile, chosen, target, writeOutput]

theorem parse_request (path dest : String) (tail : List String)
    (pathLiteral : path.startsWith "@" = false) (destLiteral : dest.startsWith "@" = false) :
    parseFlagArgs ("--set-rpath" :: path :: "--output" :: dest :: tail) {} =
      parseFlagArgs tail { values := [("--output", dest), ("--set-rpath",path)] } := by
  simp [parseFlagArgs, switches,operands,resolveValue,pathLiteral,destLiteral]
  rfl

theorem parse_one_file (path dest : String)
    (pathLiteral : path.startsWith "@" = false) (destLiteral : dest.startsWith "@" = false) :
    parseFlagArgs ["--set-rpath",path,"--output",dest,"input.elf"] {} =
      pure (.files { values := [("--output",dest),("--set-rpath",path)], files := #["input.elf"] }) := by
  rw [parse_request path dest ["input.elf"] pathLiteral destLiteral]
  simp [parseFlagArgs, switches, operands, FlagArgs.value, FlagArgs.has, List.lookup]
  rfl

private theorem io_pure_bind (x : α) (f : α → IO β) : (pure x >>= f) = f x := rfl

theorem run_parsed_output (args : List String) (a : FlagArgs) (dest : String)
    (nonempty : args.isEmpty = false) (parsed : parseFlagArgs args {} = pure (.files a))
    (chosen : a.value "--output" = some dest) (named : dest ≠ "") :
    runFlags args = (do
      try
        let debug := a.has "--debug" || (← IO.getEnv "PATCHELF_DEBUG").isSome
        Patchelf.Log.setEnabled debug
        let opts : Options := {
          debug
          pageSize := (a.value "--page-size").bind String.toNat?
          outputPath := some ⟨dest⟩
          forceRpath := a.has "--force-rpath" }
        for file in a.files do
          Patchelf.Log.debug s!"processing {file}"
          flagFile a opts file
        return (0 : UInt32)
      catch e =>
        IO.eprintln s!"patchelf: {e}"
        return (1 : UInt32)) := by
  simp [runFlags, nonempty, parsed, io_pure_bind, chosen, Option.filter, named]

end Patchelf.Research.OutputAction
