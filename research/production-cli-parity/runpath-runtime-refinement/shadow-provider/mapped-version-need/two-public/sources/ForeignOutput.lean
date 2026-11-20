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
