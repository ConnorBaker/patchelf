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

theorem parse_operand (s dest : String) (process : Bool) (literalDest : dest.startsWith "@" = false) :
    parseFlagArgs ["--set-rpath",s,"--output",dest,"input.elf"] {} process =
      (do let bytes ← resolvePathValue s 2 process
          return .files { values := [("--output",.inl dest),("--set-rpath",.inr bytes)], files := #["input.elf"] }) := by
  have left {α β : Type} (x : α) (k : α → IO β) : (pure x >>= k : IO β) = k x := rfl
  simp [parseFlagArgs,parseFlagArgs.go,switches,operands,resolveValue,literalDest,
    FlagArgs.value,FlagArgs.pathValue,FlagArgs.has,List.lookup,left]

theorem parse_one_file (path dest : String) (process : Bool)
    (pathLiteral : path.startsWith "@" = false) (destLiteral : dest.startsWith "@" = false)
    (direct : (process && path.contains '�') = false) :
    parseFlagArgs ["--set-rpath",path,"--output",dest,"input.elf"] {} process =
      pure (.files { values := [("--output",.inl dest),("--set-rpath",.inr path.toUTF8)], files := #["input.elf"] }) := by
  rw [parse_operand _ _ _ destLiteral]
  simp [resolvePathValue,operandBytes,pathLiteral,direct]
  rfl

def parsedCommand (a : FlagArgs) (dest : String) : IO UInt32 := do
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
    return (1 : UInt32)

theorem run_parsed_at {process : Bool} (args : List String) (a : FlagArgs) (dest : String)
    (wi wp : Void IO.RealWorld) (nonempty : args.isEmpty = false) (parsed : parseFlagArgs args {} process wi = .ok (.files a) wp)
    (chosen : a.value "--output" = some dest) (named : dest ≠ "") :
    runFlags args process wi = parsedCommand a dest wp := by
  have left {α β : Type} (x : α) (k : α → IO β) : (pure x >>= k : IO β) = k x := rfl
  have bound {α β : Type} {x y : IO α} (k : α → IO β) (eq : x wi = y wp) : (x >>= k) wi = (y >>= k) wp := by
    change EST.bind _ _ _ = EST.bind _ _ _
    simp only [EST.bind,eq]
  have caught {x y : IO UInt32} (k : IO.Error → IO UInt32) (eq : x wi = y wp) :
      (tryCatch x k) wi = (tryCatch y k) wp := by
    change EST.tryCatch _ _ _ = EST.tryCatch _ _ _
    simp only [EST.tryCatch,eq]
  simp [runFlags,parsedCommand,nonempty,left]
  apply bound
  apply caught
  change EST.bind (parseFlagArgs args {} process) _ wi = _
  simp [EST.bind,parsed,chosen,Option.filter,named]

theorem run_parsed_output {process : Bool} (args : List String) (a : FlagArgs) (dest : String)
    (nonempty : args.isEmpty = false) (parsed : parseFlagArgs args {} process = pure (.files a))
    (chosen : a.value "--output" = some dest) (named : dest ≠ "") :
    runFlags args process = parsedCommand a dest := by
  funext w
  exact run_parsed_at args a dest w w nonempty (by rw [parsed]; rfl) chosen named

end Patchelf.Research.OutputAction
