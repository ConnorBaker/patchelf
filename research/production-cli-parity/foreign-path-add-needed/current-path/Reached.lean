import EqualPath
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI
namespace Patchelf.CLI.ForeignCompound
open Patchelf.Research.RawNeeded

def args (path name : ByteArray) (dest : String) : FlagArgs :=
  {flags := ["--force-rpath"], values := [("--output",.inl dest),("--add-needed",.inr name),("--set-rpath",.inr path)]}

private theorem ioLeft (x : α) (f : α → IO β) : (pure x >>= f) = f x := rfl
private theorem bindPure (x : IO α) : (x >>= pure) = x := by
  funext w
  change EST.bind x _ w = x w
  cases h : x w <;> simp only [EST.bind,h] <;> rfl

theorem reached (c : Current src path) (s : StoredSource src name) (dest : String)
    (file : System.FilePath) (w₀ w₁ : Void IO.RealWorld)
    (read : IO.FS.readBinFile file w₀ = .ok src w₁)
    (foreign : (src[4]? == some 1 || src[5]? == some 2) = true)
    (agrees : checkPathRoleRequest s.effect.before s.effect.before (some (15,path)) [] = .ok ()) :
    let opts : Options := {forceRpath := true, outputPath := some dest}
    flagFile (args path name dest) opts file w₀ =
      (do Patchelf.Log.debug "using class-indexed DYNAMIC path realization"
          publishPathOrNeeded (args path name dest) opts file src (StoredNeeded.emit src s.words)
            (some (s.effect.before.map (addedDynamicStrings [name])))) w₁ := by
  dsimp only
  unfold flagFile
  change EST.bind (IO.FS.readBinFile file) _ w₀ = _
  simp only [EST.bind,read]
  simp [args,FlagArgs.has,FlagArgs.bytesValue,FlagArgs.byteStrings,FlagArgs.pathValue,
    List.lookup,foreign,currentStage c,s.selected,s.effect.source,agrees,add_stored s,
    IO.ofExcept,ioLeft,bindPure]
#print axioms reached
end Patchelf.CLI.ForeignCompound
