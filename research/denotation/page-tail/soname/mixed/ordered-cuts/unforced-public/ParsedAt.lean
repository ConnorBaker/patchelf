import Patchelf.CLI.Flags
namespace Patchelf.Research.OutputAction
open CLI
theorem run_parsed_at {process : Bool} (args : List String) (a : FlagArgs) (dest : String)
    (wi wp : Void IO.RealWorld) (nonempty : args.isEmpty = false) (parsed : parseFlagArgs args {} process wi = .ok (.files a) wp)
    (chosen : a.value "--output" = some dest) (named : dest ≠ "") :
    runFlags args process wi = (do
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
        return (1 : UInt32) : IO UInt32) wp := by
  have left {α β : Type} (x : α) (k : α → IO β) : (pure x >>= k : IO β) = k x := rfl
  have bound {α β : Type} {x y : IO α} (k : α → IO β) (eq : x wi = y wp) : (x >>= k) wi = (y >>= k) wp := by
    change EST.bind _ _ _ = EST.bind _ _ _
    simp only [EST.bind,eq]
  have caught {x y : IO UInt32} (k : IO.Error → IO UInt32) (eq : x wi = y wp) :
      (tryCatch x k) wi = (tryCatch y k) wp := by
    change EST.tryCatch _ _ _ = EST.tryCatch _ _ _
    simp only [EST.tryCatch,eq]
  simp [runFlags,nonempty,left]
  apply bound
  apply caught
  change EST.bind (parseFlagArgs args {} process) _ wi = _
  simp [EST.bind,parsed,chosen,Option.filter,named]
end Patchelf.Research.OutputAction
